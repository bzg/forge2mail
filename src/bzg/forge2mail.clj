#!/usr/bin/env bb

;; Copyright (c) Bastien Guerry
;; SPDX-License-Identifier: EPL-2.0
;; License-Filename: LICENSES/EPL-2.0.txt

(ns bzg.forge2mail
  "Project forge repositories (GitHub, Forgejo/Gitea) as Maildirs:
  issues, pull requests, comments and events become plain RFC 5322
  mails, readable by any mail client or by BONE.

  See README.org for usage and docs/spec.org for the specification."
  (:require [babashka.fs :as fs]
            [babashka.http-client :as http]
            [cheshire.core :as json]
            [clojure.edn :as edn]
            [clojure.string :as str]
            [taoensso.timbre :as log])
  (:import [java.net InetAddress URI URLEncoder]
           [java.nio.channels FileChannel]
           [java.nio.file OpenOption StandardOpenOption]
           [java.security MessageDigest]
           [java.time Instant ZoneOffset]
           [java.time.format DateTimeFormatter]
           [java.time.temporal ChronoUnit]
           [java.util Locale]))

;; ===========================================================================
;; Constants
;; ===========================================================================

(def ^:private version "0.1.0")
(def ^:private user-agent (str "forge2mail/" version))

;; ===========================================================================
;; Provider profiles
;; ===========================================================================
;; What varies between forges lives in a profile map, read by the
;; synthesizers.  A backend is a profile plus the fetch-repo-data and
;; discovery-watermark multimethods.

(defn- provider-of
  "Provider of a repo entry; :github when unset."
  [repo-cfg]
  (:provider repo-cfg :github))

(def ^:private github-profile
  "GitHub Enterprise is not supported: validate-runtime rejects any
  other :host."
  {:id-prefix    "github"             ; <github-issue-{node_id}@github.com>
   :host         "github.com"         ; Message-Id host part
   :noreply-host "users.noreply.github.com"
   :bot-suffix   "[bot]"})            ; recognise login pattern foo[bot]

(defn- profile-for
  "Profile of a repo entry.  Forgejo has no noreply host: we use
  noreply.{host}.  Unimplemented providers never get here:
  validate-runtime rejects them."
  [repo-cfg]
  (case (provider-of repo-cfg)
    :github  github-profile
    :forgejo (let [host (:host repo-cfg "codeberg.org")]
               {:id-prefix    "forgejo"
                :host         host
                :noreply-host (str "noreply." host)})))

;; ===========================================================================
;; Helpers -- hashing, hostname, URLs
;; ===========================================================================

(defn sha1-hex [^String s]
  (->> (.digest (MessageDigest/getInstance "SHA-1") (.getBytes s "UTF-8"))
       (map #(format "%02x" %))
       (apply str)))

(def hostname
  "Local hostname, sanitized for Maildir filenames; computed once."
  (delay (-> (try (.getHostName (InetAddress/getLocalHost))
                  (catch Exception _ "localhost"))
             (str/replace #"[^A-Za-z0-9_-]" "-"))))

(defn url-path-component
  "URL-encode one path segment, '/' included: encode a nested path
  segment by segment."
  [s]
  (-> (URLEncoder/encode (str s) "UTF-8")
      (str/replace "+" "%20")))

(defn- repo-url
  "https://{host}{prefix}/{owner}/{repo}: the repo's web URL when
  PREFIX is \"\", its API root with e.g. \"/api/v1/repos\"."
  [{:keys [owner repo] :as repo-cfg} prefix]
  (str "https://" (:host (profile-for repo-cfg)) prefix "/"
       (url-path-component owner) "/" (url-path-component repo)))

;; ===========================================================================
;; Helpers -- dates
;; ===========================================================================

(def ^:private rfc5322-formatter
  (DateTimeFormatter/ofPattern "EEE, dd MMM yyyy HH:mm:ss Z" Locale/ENGLISH))

(defn iso->rfc5322
  "2026-05-02T12:34:56Z => Sat, 02 May 2026 12:34:56 +0000"
  [^String iso]
  (-> iso Instant/parse (.atZone ZoneOffset/UTC) (.format rfc5322-formatter)))

(defn iso->epoch-seconds [^String iso]
  (.getEpochSecond (Instant/parse iso)))

(defn iso->utc
  "Timestamp in canonical UTC (...Z), so that string comparison is
  chronological: Forgejo emits local offsets.  Nil-safe; unparsable
  input is returned as is."
  [ts]
  (when ts
    (try (str (Instant/parse ts))
         (catch Exception _ ts))))

(defn- not-before?
  "True when timestamp TS is at or after SINCE (nil SINCE = no bound)."
  [since ts]
  (or (nil? since) (>= (compare ts since) 0)))

(defn- now-iso
  "Now in UTC, whole seconds: the format of the forges' timestamps,
  which not-before? compares as strings."
  []
  (str (.truncatedTo (Instant/now) ChronoUnit/SECONDS)))

;; ===========================================================================
;; Helpers -- RFC 2047 encoding
;; ===========================================================================

(defn ascii? [^String s]
  (every? #(< (int %) 128) s))

(defn- q-encode-word
  "S as one RFC 2047 Q encoded-word: space => _, ASCII letters, digits
  and ! * + - / as is, any other byte => =XX.  This is the charset of
  an encoded-word in a phrase (RFC 2047 section 5.3): a display name
  cannot smuggle < > @ , \" ( ) into a From: header."
  [^String s]
  (str "=?UTF-8?Q?"
       (apply str (for [b (.getBytes s "UTF-8")
                        :let [u (bit-and b 0xff)
                              c (char u)]]
                    (cond (= u 32) "_"
                          (and (< u 128)
                               (or (Character/isLetterOrDigit c)
                                   (str/includes? "!*+-/" (str c))))
                          c
                          :else (format "=%02X" u))))
       "?="))

(defn- safe-cut
  "CUT, moved back by one char if it would split a surrogate pair (an
  emoji)."
  [^String s ^long cut]
  (if (and (< 0 cut (count s))
           (Character/isHighSurrogate (.charAt s (dec cut)))
           (Character/isLowSurrogate (.charAt s cut)))
    (dec cut)
    cut))

(defn- q-encode-words
  "S as encoded-words of at most N chars, joined by folding whitespace.
  ASCII chunks are encoded too: whitespace between two encoded-words
  is dropped on decode, so the spacing survives."
  [^String s ^long n]
  (loop [s s acc []]
    (if (<= (count s) n)
      (str/join "\n " (map q-encode-word (conj acc s)))
      (let [cut (safe-cut s n)]
        (recur (subs s cut) (conj acc (subs s 0 cut)))))))

(defn rfc2047-encode-folded
  "Encode S for a header: ASCII as is, else one encoded-word, or 7-char
  words when it would exceed 75 octets (the limit holds even with
  3-byte characters)."
  [^String s]
  (let [single (q-encode-word s)]
    (cond (ascii? s)             s
          (<= (count single) 75) single
          :else                  (q-encode-words s 7))))

(defn rfc2047-encode-subject-folded
  "Encode a subject, keeping a leading Re: in clear.  ASCII passes
  through, unless the header line would exceed 998 octets."
  [^String subject]
  (let [[_ prefix text] (re-matches #"(?is)(Re:\s*)?(.*)" subject)]
    (str prefix
         (if (and (ascii? text)
                  (> (count (str "Subject: " subject)) 998))
           (q-encode-words text 21)
           (rfc2047-encode-folded text)))))

;; ===========================================================================
;; Helpers -- body normalization (line endings, line wrapping)
;; ===========================================================================

(defn- utf8-length [^String s]
  (count (.getBytes s "UTF-8")))

(defn- chars-within
  "Number of leading chars of S whose UTF-8 encoding fits in MAX-BYTES
  octets.  A surrogate pair is counted on its high half."
  [^String s ^long max-bytes]
  (loop [i 0 bytes 0]
    (if (= i (count s))
      i
      (let [c (.charAt s i)
            n (cond (Character/isLowSurrogate c)  0
                    (Character/isHighSurrogate c) 4
                    (< (int c) 0x80)              1
                    (< (int c) 0x800)             2
                    :else                         3)]
        (if (> (+ bytes n) max-bytes)
          i
          (recur (inc i) (+ bytes n)))))))

(defn- wrap-long-line
  "Split LINE into lines of at most MAX-BYTES octets, at a space when
  possible, never inside a surrogate pair."
  [^String line ^long max-bytes]
  (loop [s line acc []]
    (if (<= (utf8-length s) max-bytes)
      (conj acc s)
      (let [budget   (chars-within s max-bytes)
            space-at (str/last-index-of (subs s 0 budget) " ")
            cut      (safe-cut s (max 1 (or space-at budget)))
            ;; Skip the breaking space when we cut on it
            skip     (if (= cut space-at) 1 0)]
        (recur (subs s (+ cut skip)) (conj acc (subs s 0 cut)))))))

(defn wrap-body
  "Normalize line endings to LF and wrap lines over 998 octets."
  [^String body]
  (->> (str/split-lines (str/replace body #"\r\n?" "\n"))
       (mapcat #(wrap-long-line % 998))
       (str/join "\n")))

;; ===========================================================================
;; Helpers -- title, Message-Id, author and tag derivation
;; ===========================================================================

(defn strip-leading-brackets
  "Remove the leading [TAG] prefixes of a title, so that ours does not
  pile on the author's."
  [^String title]
  (str/triml (str/replace title #"^(\s*\[[^\]]*\]\s*)+" "")))

(defn message-id-of
  "<{prefix}-{kind}-{node-id}@{host}>, KIND being :issue, :pr, :comment
  or :event."
  [profile kind node-id]
  (str "<" (:id-prefix profile) "-" (name kind) "-" node-id
       "@" (:host profile) ">"))

(defn- angle [s] (str "<" s ">"))

(defn- quoted
  "S as an RFC 5322 quoted-string."
  [s]
  (str "\"" (str/replace s #"[\\\"]" "\\\\$0") "\""))

(defn noreply-email
  "Noreply address of a login; the local part is quoted when it holds
  RFC 5322 specials (dependabot[bot])."
  [profile login]
  (let [local (or login "ghost")]
    (str (if (re-find #"[\[\]()<>@,;:\\\"]" local) (quoted local) local)
         "@" (:noreply-host profile))))

(defn from-header
  "From: value for an author {:login :name}.  The display name falls
  back to the login, then to ghost (deleted user); it keeps the bot
  suffix and is encoded or quoted as needed."
  [profile {:keys [login name]}]
  (let [login   (or login "ghost")
        bot     (:bot-suffix profile)
        display (if (str/blank? name) login name)
        display (cond-> display
                  (and bot (str/ends-with? login bot)
                       (not (str/includes? display bot)))
                  (str " " bot))]
    (str (cond
           (not (ascii? display)) (rfc2047-encode-folded display)
           (re-find #"[^A-Za-z0-9 !#$%&'*+/=?^_`{|}~-]" display) (quoted display)
           :else display)
         " " (angle (noreply-email profile login)))))

(defn derive-tag
  "Subject tag of an issue, from its type or else its first mapped
  label; nil if none."
  [{:keys [type-mapping label-mapping]} issue-type labels]
  (or (get type-mapping issue-type)
      (some #(get label-mapping %) labels)))

;; ===========================================================================
;; State file (atomic read/write)
;; ===========================================================================

(defn state-path
  "Per-repo state file, co-located in the repo's Maildir."
  [{:keys [maildir owner repo]}]
  (str (fs/path maildir (str ".forge2mail-state-" (str/replace owner "/" "-")
                             "-" repo ".edn"))))

(defn read-state
  "Per-repo state, {} if absent or corrupt."
  [repo-cfg]
  (let [p (state-path repo-cfg)]
    (if (fs/exists? p)
      (try (edn/read-string (slurp p))
           (catch Exception e
             (log/warn "Corrupt state file" p ":" (.getMessage e))
             {}))
      {})))

(defn write-state!
  "Atomic write of the per-repo state: tmp + rename."
  [repo-cfg state]
  (let [p   (state-path repo-cfg)
        tmp (str p ".tmp")]
    (spit tmp (pr-str state))
    (fs/move tmp p {:replace-existing true :atomic-move true})))

;; ===========================================================================
;; Lockfile (per-Maildir exclusive lock)
;; ===========================================================================

(defn lock-path [maildir]
  (str (fs/path maildir ".forge2mail.lock")))

(defn acquire-lock!
  "Take the exclusive lock of MAILDIR (created if needed): an OS file
  lock, released when the returned channel is closed or the process
  ends.  Throws ex-info :lock-held if already locked."
  ^FileChannel [maildir]
  (fs/create-dirs maildir)
  (let [p  (lock-path maildir)
        ch (FileChannel/open (fs/path p)
                             (into-array OpenOption [StandardOpenOption/CREATE
                                                     StandardOpenOption/WRITE]))]
    ;; IllegalStateException: this very process already holds the lock.
    (when-not (try (.tryLock ch)
                   (catch IllegalStateException _ nil))
      (.close ch)
      (throw (ex-info (str "Maildir locked by another forge2mail: " p)
                      {:lock-held p})))
    ch))

;; ===========================================================================
;; Maildir filename + existence check
;; ===========================================================================

(defn maildir-filename
  "time.unique.host: epoch seconds of created-at, 16 hex chars of the
  Message-Id's SHA-1, hostname."
  [created-at-iso message-id host]
  (str (iso->epoch-seconds created-at-iso)
       "." (subs (sha1-hex message-id) 0 16)
       "." host))

(defn snapshot-cur
  "Set of the filenames in cur/, without the :2,flags suffix mail
  clients add.  Taken once per poll."
  [maildir]
  (let [cur-dir (fs/path maildir "cur")]
    (if (fs/exists? cur-dir)
      (into #{}
            (map #(first (str/split (fs/file-name %) #":" 2)))
            (fs/list-dir cur-dir))
      #{})))

(defn ensure-maildir! [maildir]
  (doseq [sub ["new" "cur" "tmp"]]
    (fs/create-dirs (fs/path maildir sub))))

(defn clean-stale-tmp!
  "Remove from tmp/ the files older than 36h (the Maildir convention):
  leftovers of a crash before the move into new/."
  [maildir]
  (let [cutoff (- (System/currentTimeMillis) (* 36 3600 1000))]
    (doseq [f (fs/list-dir (fs/path maildir "tmp"))
            :when (< (.toMillis (fs/last-modified-time f)) cutoff)]
      (log/warn "Removing stale tmp file:" (str f))
      (fs/delete-if-exists f))))

(defn write-eml!
  "Write a synthesized mail atomically (tmp/ then new/).  Returns
  :written, or :skipped if already in new/ or in CUR, a snapshot-cur
  set: the first state wins.  :content is only forced when written."
  [maildir cur {:keys [created-at message-id content]}]
  (let [filename (maildir-filename created-at message-id @hostname)
        newp     (fs/path maildir "new" filename)]
    (if (or (contains? cur filename) (fs/exists? newp))
      :skipped
      (let [tmp (fs/path maildir "tmp" filename)]
        (spit (str tmp) (force content))
        (fs/move tmp newp {:atomic-move true})
        :written))))

;; ===========================================================================
;; .eml synthesis
;; ===========================================================================

(defn- sanitize-header-value
  "Neutralize header injection: drop CR, and turn into a space any LF
  that is not a fold (a fold LF is followed by a space or a tab)."
  [^String v]
  (-> v
      (str/replace "\r" "")
      (str/replace #"\n(?![ \t])" " ")))

(defn- eml-string
  "The .eml text for [name value] header pairs and a body."
  [headers body]
  (str (str/join "\n" (for [[k v] headers]
                        (str k ": " (sanitize-header-value (str v)))))
       "\n\n"
       body))

(defn- with-footer
  "TEXT followed by the signature separator and URL."
  [text url]
  (str text "\n\n-- \n" url "\n"))

(defn- synth-mail
  "Assemble the mail of KIND for ITEM ({:node-id :created-at :author}):
  common headers + EXTRA-HEADERS.  Returns {:message-id :created-at
  :subject :content}; :content is a delay (BODY may be one too), so a
  mail already in the Maildir costs nothing."
  [repo-cfg kind {:keys [node-id created-at author]}
   {:keys [subject body extra-headers]}]
  (let [profile (profile-for repo-cfg)
        msg-id  (message-id-of profile kind node-id)
        list-id (angle (:list-id repo-cfg))
        headers (into [["From"                      (from-header profile author)]
                       ["To"                        list-id]
                       ["Date"                      (iso->rfc5322 created-at)]
                       ["Subject"                   (rfc2047-encode-subject-folded subject)]
                       ["Message-Id"                msg-id]
                       ["List-Id"                   list-id]
                       ["MIME-Version"              "1.0"]
                       ["Content-Type"              "text/plain; charset=utf-8"]
                       ["Content-Transfer-Encoding" "8bit"]
                       ["X-Mailer"                  user-agent]]
                      extra-headers)]
    {:message-id msg-id
     :created-at created-at
     :subject    subject
     :content    (delay (eml-string headers (force body)))}))

(defn- root-extra-headers
  "Headers of a root (issue or PR) mail."
  [{:keys [url labels issue-type]}]
  (cond-> []
    url          (conj ["Archived-At" (angle url)])
    (seq labels) (conj ["X-GitHub-Labels"
                        (rfc2047-encode-folded (str/join ", " labels))])
    issue-type   (conj ["X-GitHub-Type" (rfc2047-encode-folded issue-type)])))

(defn- reply-extra-headers
  "Headers of a reply (comment or event) mail."
  [parent-message-id archived-at]
  (cond-> [["In-Reply-To" parent-message-id]
           ["References"  parent-message-id]]
    archived-at (conj ["Archived-At" (angle archived-at)])))

(defn synth-issue
  "Root mail of an issue."
  [repo-cfg {:keys [title body labels issue-type url] :as issue}]
  (let [tag (derive-tag repo-cfg issue-type labels)]
    (synth-mail repo-cfg :issue issue
                {:subject (str/trimr (str (when tag (str "[" tag "] "))
                                          (strip-leading-brackets (or title ""))))
                 :body    (delay (with-footer (wrap-body (or body "")) url))
                 :extra-headers (root-extra-headers issue)})))

(defn synth-pr
  "Root mail of a PR: description + .patch (:patch-content, possibly a
  delay) + URL footer."
  [{:keys [pr-tag] :as repo-cfg} {:keys [title body patch-content url] :as pr}]
  (synth-mail repo-cfg :pr pr
              {:subject (str/trimr (str "[" pr-tag "] "
                                        (strip-leading-brackets (or title ""))))
               :body    (delay
                          (let [patch (force patch-content)]
                            (str (str/join "\n\n"
                                           (cond-> []
                                             (not (str/blank? body)) (conj (wrap-body body))
                                             patch                   (conj (wrap-body patch))
                                             :always                 (conj (str "-- \n" url))))
                                 "\n")))
               :extra-headers (root-extra-headers pr)}))

(defn synth-comment
  "Reply mail of a comment, threaded under its parent."
  [repo-cfg
   {:keys [body parent-message-id parent-subject parent-url comment-id]
    :as comment}]
  (let [url (str parent-url (when comment-id (str "#issuecomment-" comment-id)))]
    (synth-mail repo-cfg :comment comment
                {:subject (str "Re: " parent-subject)
                 :body    (delay (with-footer (wrap-body (or body "")) url))
                 :extra-headers (reply-extra-headers parent-message-id
                                                     (when parent-url url))})))

(defn synth-event
  "Reply mail of an event, authored by its :actor; the body is the
  mapped command."
  [repo-cfg
   {:keys [event-type actor command parent-message-id parent-subject parent-url]
    :as event}]
  (synth-mail repo-cfg :event (assoc event :author actor)
              {:subject (str "Re: " parent-subject)
               :body    (with-footer command parent-url)
               :extra-headers
               (cond-> (reply-extra-headers parent-message-id parent-url)
                 ;; Not `name`: it would drop the namespace of :label-added/acked.
                 event-type (conj ["X-GitHub-Event"
                                   (subs (str event-type) 1)]))}))

;; ===========================================================================
;; Config loading + validation
;; ===========================================================================

(defn provider-from-host
  "Backend of a hostname, for known instances and conventional names;
  nil when it cannot be told."
  [host]
  (let [h (str/lower-case host)]
    (cond
      (= h "github.com")                             :github
      (= h "codeberg.org")                           :forgejo
      (re-find #"forgejo|gitea" h)                   :forgejo
      (str/includes? h "gitlab")                     :gitlab
      (or (= h "sr.ht") (str/ends-with? h ".sr.ht")) :sourcehut)))

(defn parse-repo-url
  "https://host/owner/repo[.git][/] => {:host :owner :repo}, plus
  :provider when deducible.  Only GitLab nests: its subgroups fold
  into :owner.  Throws on any other shape."
  [url]
  (let [uri  (try (URI. url) (catch Exception _ nil))
        host (some-> uri .getHost str/lower-case)
        segs (some->> uri .getPath (re-seq #"[^/]+"))
        provider (some-> host provider-from-host)]
    (when (or (nil? host)
              (if (= provider :gitlab) (< (count segs) 2) (not= (count segs) 2)))
      (throw (ex-info (str "Cannot parse repo URL"
                           " (expected https://host/owner/repo): " url)
                      {:url url})))
    (cond-> {:host  host
             :owner (str/join "/" (butlast segs))
             :repo  (str/replace (last segs) #"\.git$" "")}
      provider (assoc :provider provider))))

(def bone-defaults
  "Subject tags and event commands of a repo that does not set them,
  matching BONE's default config: [BUG], [PATCH] and [POLL]/[TODO]
  labels; Closed, Applied, Not closed and Owned-by commands (the !
  prefix is valid in both its command syntaxes).  Label and type names
  are the stock ones of GitHub and Forgejo/Gitea.  A key set in the
  config replaces its default; {} turns it off."
  {:pr-tag        "PATCH"
   :type-mapping  {"Bug" "BUG" "Feature" "POLL" "Task" "TODO"}
   :label-mapping {"bug"         "BUG"  "Kind/Bug"         "BUG"
                   "enhancement" "POLL" "Kind/Enhancement" "POLL"
                   "Kind/Feature" "POLL"}
   :event-mapping {:closed   "!Closed."
                   :merged   "!Applied."
                   :reopened "!Not closed."
                   :assigned "!Owned-by: {assignee}"}})

(defn normalize-repo-config
  "Fill in bone-defaults, expand :url (explicit keys win), and set
  :maildir to the repo's own or else OUTPUT-MAILDIR."
  [output-maildir repo-cfg]
  (let [cfg     (merge bone-defaults
                       (some-> (:url repo-cfg) parse-repo-url)
                       repo-cfg)
        maildir (or (:maildir cfg) output-maildir)]
    (cond-> cfg
      maildir (assoc :maildir maildir))))

(def ^:private repo-checks
  "Repo key => [valid? expectation].  :owner, :repo and :list-id are
  required."
  (let [text    [#(and (string? %) (not (str/blank? %))) "a non-blank string"]
        mapping (fn [key? keys-name]
                  [#(and (map? %) (every? key? (keys %)) (every? string? (vals %)))
                   (str "a map of " keys-name " to strings")])]
    (merge (zipmap [:owner :repo :list-id :url :host :maildir :token-env :pr-tag]
                   (repeat text))
           {:provider          [#{:github :forgejo :gitlab :sourcehut}
                                "one of :github, :forgejo, :gitlab, :sourcehut"]
            :poll-interval-min [pos-int? "a positive integer"]
            :initial-fetch     [#(or (#{:none :all} %)
                                     (and (map? %) (pos-int? (:days %))))
                                ":none, :all or {:days N}"]
            :type-mapping      (mapping string? "strings")
            :label-mapping     (mapping string? "strings")
            :event-mapping     (mapping keyword? "keywords")})))

(defn shape-errors
  "Error strings for a config of the wrong shape."
  [{:keys [repos output-maildir] :as config}]
  (cond
    (not (map? config))                     ["The config must be a map"]
    (not (and (vector? repos) (seq repos))) [":repos must be a non-empty vector"]
    :else
    (concat
     (when-not (or (nil? output-maildir)
                   ((first (:maildir repo-checks)) output-maildir))
       [":output-maildir must be a non-blank string"])
     (for [[i repo-cfg]          (map-indexed vector repos)
           [k [valid? expected]] repo-checks
           :let  [v (get repo-cfg k ::absent)]
           :when (if (= v ::absent)
                   (#{:owner :repo :list-id} k)
                   (not (valid? v)))]
       (format "Repo #%d: %s must be %s" (inc i) k expected)))))

(defn load-config
  "Read the EDN config at PATH and normalize its repos.  Maildir paths
  are made absolute, so that variants of one directory lock as one."
  [path]
  (let [{:keys [repos output-maildir] :as config} (edn/read-string (slurp path))
        absolute  #(str (fs/normalize (fs/absolutize %)))
        normalize (fn [repo-cfg]
                    (let [{:keys [maildir] :as cfg}
                          (normalize-repo-config output-maildir repo-cfg)]
                      (cond-> cfg
                        (and (string? maildir) (not (str/blank? maildir)))
                        (update :maildir absolute))))]
    (cond-> config
      (sequential? repos)
      (assoc :repos (mapv #(cond-> % (map? %) normalize) repos)))))

(defn- duplicates
  "Values appearing more than once in COLL."
  [coll]
  (->> coll frequencies (filter #(> (val %) 1)) (mapv key)))

(def ^:private implemented-providers #{:github :forgejo})

(defn- repo-error
  "Error string, or nil, for one repo entry: provider, GitHub
  constraints, token present in ENV."
  [env {:keys [owner repo host token-env provider url] :as repo-cfg}]
  (let [github? (= :github (provider-of repo-cfg))
        error   (cond
                  (and url (nil? provider))
                  (str "cannot deduce provider from " url "; set :provider")

                  (not (implemented-providers (provider-of repo-cfg)))
                  (format "provider %s is not implemented yet (available: %s)"
                          provider (str/join ", " (sort implemented-providers)))

                  (and github? host (not= host "github.com"))
                  (str "GitHub Enterprise is not supported (:host " host ")")

                  (and github? (str/blank? token-env))
                  ":token-env is required for :github"

                  (and token-env (str/blank? (get env token-env)))
                  (str "env var " token-env " not set"))]
    (when error (format "Repo %s/%s: %s" owner repo error))))

(defn validate-runtime
  "Error strings for what a well-shaped config needs to run, given ENV
  (the environment variables): a Maildir per repo, implemented
  providers, tokens, no shared state file, unique :list-id."
  [{:keys [repos]} env]
  (vec
   (concat
    (for [{:keys [owner repo maildir]} repos
          :when (not maildir)]
      (format "Repo %s/%s: no :maildir and no top-level :output-maildir"
              owner repo))
    (for [state (duplicates (map state-path (filter :maildir repos)))]
      (str "Several :repos entries would share the state file " state))
    (when-let [dups (seq (duplicates (map :list-id repos)))]
      [(str "Duplicate :list-id values across repos: "
            (str/join ", " dups))])
    (keep #(repo-error env %) repos))))

(defn- missing-parents
  "Error strings for the Maildirs whose parent directory is missing."
  [repos]
  (for [parent (distinct (keep fs/parent (keep :maildir repos)))
        :when  (not (fs/exists? parent))]
    (str "Parent of Maildir does not exist: " parent)))

(defn- die!
  "Log each message as an error, then exit 1."
  [& msgs]
  (run! #(log/error %) msgs)
  (System/exit 1))

(defn- load-and-validate-config!
  "Load the config; log its errors and exit if any."
  [path]
  (when-not (fs/exists? path)
    (die! (str "Config file not found: " path)))
  (let [config (try (load-config path)
                    (catch Exception e
                      (die! (str "Could not parse " path ": " (.getMessage e)))))]
    (some->> (or (seq (shape-errors config))
                 (seq (concat (missing-parents (:repos config))
                              (validate-runtime config (System/getenv)))))
             (apply die!))
    config))

;; ===========================================================================
;; HTTP
;; ===========================================================================

(def ^:private max-retries 3)
(def ^:private http-timeout-ms 60000)   ; per request, connection included
(def ^:private max-retry-wait-ms 60000) ; a longer Retry-After fails the poll

(defn- http-body
  "Run REQUEST (a thunk returning an HTTP response) and return the body
  of a 200.  Retries, with exponential backoff, I/O errors (timeouts
  included), 429, 5xx and any response with Retry-After (which then
  sets the wait); throws otherwise, or when asked to wait more than
  max-retry-wait-ms: the next poll will retry."
  [label request]
  (loop [attempt 0]
    (let [{:keys [status body headers error]}
          (try (request) (catch java.io.IOException e {:error e}))
          retry-after (get headers "retry-after")
          wait        (or (some-> retry-after parse-long (* 1000))
                          (long (* 1000 (Math/pow 2 attempt))))]
      (cond
        (= status 200) body

        (and (< attempt max-retries)
             (<= wait max-retry-wait-ms)
             (or error retry-after (= status 429) (>= status 500)))
        (do
          (log/warn (format "%s: %s; retrying in %d ms (attempt %d/%d)"
                            label (or status (ex-message error)) wait
                            (inc attempt) max-retries))
          (Thread/sleep wait)
          (recur (inc attempt)))

        error (throw error)

        :else
        (throw (ex-info (str label ": HTTP " status
                             (some->> ({401 "auth failed" 403 "forbidden"
                                        404 "not found"   429 "rate limited"}
                                       status)
                                      (format " (%s)")))
                        {:status status}))))))

(defn- fetch-patch
  "Patch of a PR, from the API of the forge: unlike its web site, the
  API takes the token, so the web rate limit does not apply and
  private repos work.  A 4xx other than 429 means the patch is not to
  be had: nil (logged), and the mail is written without its diff, for
  good.  Anything else (I/O, 5xx, rate limit) throws, so that the poll
  fails and retries it next time rather than freezing a diffless mail."
  [repo-cfg token url]
  (let [github? (= :github (provider-of repo-cfg))
        headers (cond-> {"User-Agent" user-agent}
                  github? (assoc "Accept" "application/vnd.github.patch")
                  token   (assoc "Authorization"
                                 (str (if github? "Bearer " "token ") token)))]
    (try (http-body url #(http/get url {:headers headers
                                        :timeout http-timeout-ms
                                        :throw   false}))
         (catch clojure.lang.ExceptionInfo e
           (let [status (:status (ex-data e))]
             (when-not (and status (<= 400 status 499) (not= status 429))
               (throw e))
             (log/warn "No patch from" url "-- body will lack diff:" (ex-message e))
             nil)))))

;; ===========================================================================
;; Backend contract
;; ===========================================================================
;; The polling loop talks to a forge through these two multimethods.
;; Both backends return the same normalized shapes:
;;
;;   item    {:node-id :number :title :body :created-at :updated-at
;;            :author :labels :issue-type :url :comments :events
;;            :patch-url (PRs only, on the API)}
;;   comment {:node-id :body :created-at :author :comment-id}
;;   event   {:event-id :raw-type :created-at :actor :assignee :label}
;;           :raw-type: :closed :reopened :merged :assigned :labeled
;;   author / actor / assignee {:login :name}

(defmulti fetch-repo-data
  "Issues and PRs updated since SINCE (nil: all), normalized, with
  their comments and events: {:issues [item …] :prs [item …]}."
  (fn [repo-cfg _token _since] (provider-of repo-cfg)))

(defmulti discovery-watermark
  "Latest :updated-at on the forge, or now if it has neither issue nor
  PR.  Seeds the watermark of :initial-fetch :none."
  (fn [repo-cfg _token] (provider-of repo-cfg)))

(defn- max-iso [items]
  (when (seq items) (apply max-key iso->epoch-seconds items)))

;; ===========================================================================
;; GitHub backend (GraphQL)
;; ===========================================================================

(defn- gh-graphql
  "GraphQL POST; returns :data.  GraphQL errors throw, flagged
  :cursor-expired? when they mention the cursor."
  [token query variables]
  (let [request {:headers {"Authorization" (str "Bearer " token)
                           "Accept"        "application/vnd.github+json"
                           "Content-Type"  "application/json"
                           "User-Agent"    user-agent}
                 :body    (json/generate-string {:query query :variables variables})
                 :timeout http-timeout-ms
                 :throw   false}
        {:keys [data errors]}
        (-> (http-body "GitHub" #(http/post "https://api.github.com/graphql" request))
            (json/parse-string true))]
    (when errors
      (throw (ex-info (str "GraphQL errors: " (str/join "; " (map :message errors)))
                      {:errors          errors
                       :cursor-expired? (some #(re-find #"(?i)cursor" (str (:message %)))
                                              errors)})))
    data))

;; Issues and PRs have near-identical queries.  Only issues take a
;; server-side `since` and have an issueType; only PRs have
;; MergedEvent.

(def ^:private gh-actor "{ login ... on User { name } }")

(defn- gh-comments
  "Selection of the comments connection; ARGS is \"\" or an `after`."
  [args]
  (str "comments(first: 100" args ") {
          pageInfo { hasNextPage endCursor }
          nodes { id databaseId body createdAt author " gh-actor " } }"))

(defn- gh-timeline
  "Selection of the timelineItems connection of an issue or PR."
  [pr? args]
  (let [event #(str "... on " %1 " { id createdAt actor " gh-actor " " %2 " }\n")]
    (str "timelineItems(first: 100" args ", itemTypes: [CLOSED_EVENT, REOPENED_EVENT, "
         (when pr? "MERGED_EVENT, ") "ASSIGNED_EVENT, LABELED_EVENT]) {
          pageInfo { hasNextPage endCursor }
          nodes { __typename
            " (event "ClosedEvent" "")
         (event "ReopenedEvent" "")
         (when pr? (event "MergedEvent" ""))
         (event "AssignedEvent" "assignee { ... on User { login name } }")
         (event "LabeledEvent" "label { name }")
         "} }")))

(defn- gh-list-query
  "Query for one page of issues (or PRs), most recently updated first."
  [pr?]
  (str "query ($owner: String!, $name: String!, $cursor: String"
       (when-not pr? ", $since: DateTime") ") {
     repository(owner: $owner, name: $name) {
       " (if pr? "pullRequests" "issues") "(first: 25, after: $cursor, "
       (when-not pr? "filterBy: {since: $since}, ")
       "orderBy: {field: UPDATED_AT, direction: DESC}) {
         pageInfo { hasNextPage endCursor }
         nodes {
           id number title body createdAt updatedAt url
           author " gh-actor "
           labels(first: 20) { nodes { name } }
           " (when-not pr? "issueType { name }") "
           " (gh-comments "") "
           " (gh-timeline pr? "") "
         } } } }"))

(defn- gh-page-query
  "Query for a further page of a sub-connection of one issue or PR."
  [pr? selection]
  (str "query ($id: ID!, $cursor: String!) {
     node(id: $id) { ... on " (if pr? "PullRequest" "Issue") " { " selection " } } }"))

(def ^:private gh-queries
  "pr? => {:list, :comments, :timelineItems} query strings."
  (into {} (for [pr? [false true]]
             [pr? {:list          (gh-list-query pr?)
                   :comments      (gh-page-query pr? (gh-comments ", after: $cursor"))
                   :timelineItems (gh-page-query pr? (gh-timeline pr? ", after: $cursor"))}])))

(def ^:private gh-discovery-query
  "query ($owner: String!, $name: String!) {
     repository(owner: $owner, name: $name) {
       issues(first: 1, orderBy: {field: UPDATED_AT, direction: DESC}) {
         nodes { updatedAt }
       }
       pullRequests(first: 1, orderBy: {field: UPDATED_AT, direction: DESC}) {
         nodes { updatedAt }
       }
     }
   }")

(defn- gh-paginate
  "Raw issue (or PR) nodes updated since SINCE, newest first.  PRs have
  no server-side filter: stop at the first older node.  Restarts once
  on an expired cursor."
  [token {:keys [owner repo]} pr? since]
  (let [fresh? #(not-before? since (:updatedAt %))
        run    (fn []
                 (loop [cursor nil acc []]
                   (let [{:keys [nodes pageInfo]}
                         (-> (gh-graphql token (get-in gh-queries [pr? :list])
                                         (cond-> {:owner owner :name repo :cursor cursor}
                                           (not pr?) (assoc :since since)))
                             :repository
                             (get (if pr? :pullRequests :issues)))
                         acc (into acc (take-while fresh?) nodes)]
                     (if (and (:hasNextPage pageInfo) (every? fresh? nodes))
                       (recur (:endCursor pageInfo) acc)
                       acc))))]
    (try (run)
         (catch clojure.lang.ExceptionInfo e
           (when-not (:cursor-expired? (ex-data e))
             (throw e))
           (log/warn "Cursor expired; restarting pagination from start")
           (run)))))

(defn- gh-all-nodes
  "All nodes of sub-connection K (:comments, :timelineItems) of a raw
  node, following the pages past the first 100."
  [token pr? node k]
  (loop [{:keys [nodes pageInfo]} (get node k)
         acc []]
    (let [acc (into acc nodes)]
      (if (:hasNextPage pageInfo)
        (recur (-> (gh-graphql token (get-in gh-queries [pr? k])
                               {:id (:id node) :cursor (:endCursor pageInfo)})
                   :node
                   (get k))
               acc)
        acc))))

(defn- gh-actor->author
  "GraphQL actor => {:login :name}."
  [actor]
  (when actor (select-keys actor [:login :name])))

(defn- gh-comment [c]
  {:node-id    (:id c)
   :body       (:body c)
   :created-at (:createdAt c)
   :author     (gh-actor->author (:author c))
   :comment-id (:databaseId c)})

(defn- gh-event
  "Normalize a timeline node; nil for unrecognized __typename."
  [{:keys [__typename id createdAt actor assignee label]}]
  (when-let [raw-type ({"ClosedEvent"   :closed
                        "ReopenedEvent" :reopened
                        "MergedEvent"   :merged
                        "AssignedEvent" :assigned
                        "LabeledEvent"  :labeled} __typename)]
    {:event-id   id
     :raw-type   raw-type
     :created-at createdAt
     :actor      (gh-actor->author actor)
     :assignee   (gh-actor->author assignee)
     :label      (:name label)}))

(defn- gh-item
  "Normalize a raw issue/PR node, given all its comment and timeline
  nodes."
  [pr? node comment-nodes timeline-nodes]
  (cond-> {:node-id    (:id node)
           :number     (:number node)
           :title      (:title node)
           :body       (:body node)
           :created-at (:createdAt node)
           :updated-at (:updatedAt node)
           :author     (gh-actor->author (:author node))
           :labels     (mapv :name (get-in node [:labels :nodes]))
           :issue-type (get-in node [:issueType :name])
           :url        (:url node)
           :comments   (mapv gh-comment comment-nodes)
           :events     (vec (keep gh-event timeline-nodes))}
    ;; https://github.com/o/r/pull/7 => the API URL of the same PR
    pr? (assoc :patch-url
               (str/replace (:url node) #"^https://github\.com/(.+)/pull/(\d+)$"
                            "https://api.github.com/repos/$1/pulls/$2"))))

(defmethod fetch-repo-data :github [repo-cfg token since]
  (let [fetch (fn [pr?]
                (mapv #(gh-item pr? %
                                (gh-all-nodes token pr? % :comments)
                                (gh-all-nodes token pr? % :timelineItems))
                      (gh-paginate token repo-cfg pr? since)))]
    {:issues (fetch false)
     :prs    (fetch true)}))

(defmethod discovery-watermark :github [{:keys [owner repo]} token]
  (let [data (:repository (gh-graphql token gh-discovery-query
                                      {:owner owner :name repo}))]
    (or (max-iso (keep #(-> data % :nodes first :updatedAt)
                       [:issues :pullRequests]))
        (now-iso))))

;; ===========================================================================
;; Forgejo / Gitea backend (REST)
;; ===========================================================================
;; Issues and PRs share /issues (PRs have :pull_request).  Comments
;; and events both come from /issues/{n}/timeline: the endpoint
;; /issues/{n}/comments is not paginated.  The token is optional
;; (anonymous polling).

(def ^:private forgejo-page-limit 50)   ; Forgejo/Gitea cap

(defn- fj-utc-times
  "Raw Forgejo item with its timestamps in UTC (see iso->utc)."
  [item]
  (cond-> item
    (:created_at item) (update :created_at iso->utc)
    (:updated_at item) (update :updated_at iso->utc)))

(defn- fj-get
  "Forgejo REST GET => parsed JSON, list items with UTC timestamps."
  [token url query]
  (let [request {:headers      (cond-> {"Accept"     "application/json"
                                        "User-Agent" user-agent}
                                 token (assoc "Authorization" (str "token " token)))
                 :query-params query
                 :timeout      http-timeout-ms
                 :throw        false}
        body    (-> (http-body "Forgejo" #(http/get url request))
                    (json/parse-string true))]
    (cond->> body
      (sequential? body) (mapv fj-utc-times))))

(defn- fj-paginate
  "All items of a Forgejo endpoint, page by page until an empty one.  A
  short page is not the last (the timeline filters after paging); a
  repeated page means `page` is ignored."
  [token url query]
  (loop [page 1 prev nil acc []]
    (let [items (fj-get token url (assoc query
                                         :page  page
                                         :limit forgejo-page-limit))]
      (if (or (empty? items) (= items prev))
        acc
        (recur (inc page) items (into acc items))))))

(defn- fj-author [user]
  (when user {:login (:login user) :name (:full_name user)}))

(defn- fj-comment [c]
  {:node-id    (str (:id c))
   :body       (:body c)
   :created-at (:created_at c)
   :author     (fj-author (:user c))
   :comment-id (:id c)})

(defn- fj-event
  "Normalize a timeline entry; nil for unmapped types."
  [e]
  (when-let [raw-type (case (:type e)
                        "close"      :closed
                        "reopen"     :reopened
                        "merge_pull" :merged
                        ;; Also emitted on unassignment, flagged :removed_assignee.
                        "assignees"  (when-not (:removed_assignee e)
                                       :assigned)
                        ;; Also emitted on removal, with an empty body.
                        "label"      (when (= "1" (:body e)) :labeled)
                        nil)]
    {:event-id   (str (:id e))
     :raw-type   raw-type
     :created-at (:created_at e)
     :actor      (fj-author (:user e))
     :assignee   (fj-author (:assignee e))
     :label      (get-in e [:label :name])}))

(defn- fj-pr? [item] (some? (:pull_request item)))

(defn- fj-issues-url [repo-cfg]
  (str (repo-url repo-cfg "/api/v1/repos") "/issues"))

(defn- fj-item
  "Normalize a raw /issues item (issue or PR), given its timeline."
  [repo-cfg i timeline]
  (let [pr? (fj-pr? i)
        url (str (repo-url repo-cfg "")
                 (if pr? "/pulls/" "/issues/") (:number i))]
    (cond-> {:node-id    (str (:id i))
             :number     (:number i)
             :title      (:title i)
             :body       (:body i)
             :created-at (:created_at i)
             :updated-at (:updated_at i)
             :author     (fj-author (:user i))
             :labels     (mapv :name (:labels i))
             :url        url
             :comments   (into [] (comp (filter #(= "comment" (:type %)))
                                        (map fj-comment))
                               timeline)
             :events     (vec (keep fj-event timeline))}
      pr? (assoc :patch-url (str (repo-url repo-cfg "/api/v1/repos")
                                 "/pulls/" (:number i) ".patch")))))

(defmethod fetch-repo-data :forgejo [repo-cfg token since]
  ;; Items come in creation order and `sort` is ignored: no early stop.
  ;; `since` filters server-side; we re-check.
  (let [issues-url (fj-issues-url repo-cfg)
        item       (fn [i]
                     (fj-item repo-cfg i
                              (fj-paginate token
                                           (str issues-url "/" (:number i) "/timeline")
                                           {})))
        items      (->> (fj-paginate token issues-url
                                     (cond-> {:state "all" :type "all"}
                                       since (assoc :since since)))
                        (filter #(not-before? since (:updated_at %))))
        {prs true issues false} (group-by fj-pr? items)]
    {:issues (mapv item issues)
     :prs    (mapv item prs)}))

(defmethod discovery-watermark :forgejo [repo-cfg token]
  ;; Listed by creation date: take the max over the first page.
  (or (max-iso (keep :updated_at
                     (fj-get token (fj-issues-url repo-cfg)
                             {:state "all" :type "all"
                              :page 1 :limit forgejo-page-limit})))
      (now-iso)))

;; ===========================================================================
;; Event mapping (provider-agnostic)
;; ===========================================================================

(defn- sanitize-label
  "Label name as the name of a :label-added/… keyword: lowercase, each
  run of characters other than a-z 0-9 - replaced by one dash."
  [^String name]
  (-> name
      str/lower-case
      (str/replace #"[^a-z0-9-]+" "-")
      (str/replace #"^-+|-+$" "")))

(defn- event->command
  "Normalized event => {:node-id :event-type :created-at :actor
  :command} for synth-event, or nil without a rule in EVENT-MAPPING.
  A :labeled event looks up :label-added/<label>; {assignee} expands
  to the assignee's noreply address (ghost's if unknown)."
  [event-mapping profile {:keys [event-id raw-type created-at actor assignee label]}]
  (let [key (if (= raw-type :labeled)
              (some->> label sanitize-label not-empty (keyword "label-added"))
              raw-type)]
    (when-let [tmpl (and key (get event-mapping key))]
      {:node-id    event-id
       :event-type key
       :created-at created-at
       :actor      actor
       :command    (str/replace tmpl "{assignee}"
                                (noreply-email profile (:login assignee)))})))

;; ===========================================================================
;; Per-repo polling
;; ===========================================================================

(defn- item-mails
  "Mails of an enriched issue or PR: its root (built by SYNTH-ROOT),
  one reply per comment and per mapped event."
  [repo-cfg synth-root {:keys [url comments events] :as item}]
  (let [root   (synth-root repo-cfg item)
        parent {:parent-message-id (:message-id root)
                :parent-subject    (:subject root)
                :parent-url        url}]
    (concat [root]
            (map #(synth-comment repo-cfg (merge parent %)) comments)
            (->> events
                 (keep #(event->command (:event-mapping repo-cfg)
                                        (profile-for repo-cfg) %))
                 (map #(synth-event repo-cfg (merge parent %)))))))

(def ^:private clock-skew-margin-s 300)

(defn- compute-new-watermark
  "new-wm = min over both sides (issues, PRs) of their latest
  :updated-at.  A side with nothing newer than OLD-WM -- empty, or
  only holding the items at the watermark, which an inclusive `since`
  returns again -- had nothing updated up to FETCH-START (our clock),
  so it counts as fetch-start minus a margin for clock skew: a quiet
  side never holds the watermark back.  Never before OLD-WM."
  [old-wm fetch-start issues prs]
  (let [floor (str (.minusSeconds (Instant/parse fetch-start) clock-skew-margin-s))
        side  #(let [latest (max-iso (keep :updated-at %))]
                 (if (and latest (or (nil? old-wm) (pos? (compare latest old-wm))))
                   latest
                   floor))
        wm    (first (sort [(side issues) (side prs)]))]
    (if (and old-wm (pos? (compare old-wm wm))) old-wm wm)))

(defn- start-watermark
  "Watermark to poll from: the saved one, else per :initial-fetch --
  nil for :all, N days ago for {:days N}, the forge's latest update
  for :none.  In UTC: old states may hold local offsets."
  [repo-cfg token state]
  (let [initial-fetch (:initial-fetch repo-cfg :none)]
    (iso->utc
     (cond
       (:wm-graphql state)    (:wm-graphql state)
       (= initial-fetch :all) nil
       (map? initial-fetch)   (str (.minus (Instant/parse (now-iso))
                                           (long (:days initial-fetch))
                                           ChronoUnit/DAYS))
       :else                  (discovery-watermark repo-cfg token)))))

(defn- write-mails!
  "Write the mails of the given issues and PRs; a patch is only
  fetched if its mail gets written.  Returns {:written n :skipped n}."
  [{:keys [maildir] :as repo-cfg} token issues prs]
  (let [cur        (snapshot-cur maildir)
        with-patch #(assoc % :patch-content
                           (delay (fetch-patch repo-cfg token (:patch-url %))))]
    (->> (concat (mapcat #(item-mails repo-cfg synth-issue %) issues)
                 (mapcat #(item-mails repo-cfg synth-pr (with-patch %)) prs))
         (map #(write-eml! maildir cur %))
         frequencies
         (merge {:written 0 :skipped 0}))))

(defn- poll-repo!
  "Poll one repo: fetch, write the mails, save the new watermark
  (:wm-graphql, a historic name).  The first poll of an :initial-fetch
  :none repo only seeds the watermark.  Returns {:written n :skipped
  n}."
  [{:keys [maildir owner repo token-env] :as repo-cfg}]
  (ensure-maildir! maildir)
  (clean-stale-tmp! maildir)
  (let [token    (some-> token-env System/getenv)
        tag      (format "[%s/%s]" owner repo)
        state    (read-state repo-cfg)
        save-wm  #(write-state! repo-cfg (assoc state :wm-graphql %))
        seeding? (and (nil? (:wm-graphql state))
                      (= :none (:initial-fetch repo-cfg :none)))
        wm       (start-watermark repo-cfg token state)]
    (if seeding?
      (do (log/info tag "Discovery: setting watermark to" wm)
          (save-wm wm)
          {:written 0 :skipped 0})
      (let [_ (log/info tag "Polling since" (or wm "<all>"))
            fetch-start (now-iso)
            {:keys [issues prs]} (fetch-repo-data repo-cfg token wm)
            _ (log/info tag (format "  issues=%d prs=%d" (count issues) (count prs)))
            counters (write-mails! repo-cfg token issues prs)
            wm-new   (compute-new-watermark wm fetch-start issues prs)]
        (save-wm wm-new)
        (log/info tag (format "  wrote=%d skipped=%d new-wm=%s"
                              (:written counters) (:skipped counters) wm-new))
        counters))))

(defn- try-poll-repo!
  "poll-repo!, or nil after logging the failure."
  [{:keys [owner repo] :as repo-cfg}]
  (try (poll-repo! repo-cfg)
       (catch Exception e
         (log/error (format "[%s/%s] poll failed: %s" owner repo (.getMessage e)))
         nil)))

;; ===========================================================================
;; CLI commands
;; ===========================================================================

(defn cmd-test-config [opts]
  (let [config (load-and-validate-config! (:config opts))]
    (log/info "✓ Config OK" (format "(%d repos)" (count (:repos config))))
    (doseq [r (:repos config)]
      (log/info " -" (format "%s/%s (%s on %s) => %s"
                             (:owner r) (:repo r)
                             (name (provider-of r))
                             (:host (profile-for r))
                             (:maildir r))))))

(defn- poll-maildir!
  "Poll the repos of MAILDIR under its lock.  Returns one result per
  repo (counters, or nil on failure), or [nil] if the Maildir is
  locked."
  [[maildir repo-cfgs]]
  (try
    (with-open [_lock (acquire-lock! maildir)]
      (mapv try-poll-repo! repo-cfgs))
    (catch clojure.lang.ExceptionInfo e
      (when-not (:lock-held (ex-data e))
        (throw e))
      (log/error (.getMessage e) "-- skipping")
      [nil])))

(defn cmd-poll [opts]
  (let [config  (load-and-validate-config! (:config opts))
        results (vec (mapcat poll-maildir! (group-by :maildir (:repos config))))
        totals  (apply merge-with + {:written 0 :skipped 0} results)]
    (log/info "Total wrote:" (:written totals) "skipped:" (:skipped totals))
    ;; Non-zero exit so cron/systemd notice a partial or failed run.
    (when (some nil? results) (System/exit 1))))

(defn- backoff-snooze-ms
  "Wait after N consecutive failures: nil under 5, then 1h, 2h, 4h…
  capped at 24h."
  [failures]
  (when (and failures (>= failures 5))
    (long (min 86400000        ; 24h cap
               (* 3600000 (Math/pow 2 (- failures 5)))))))

(defn- ms-until-due
  "Time before a repo is due again, given its watch record {:at
  epoch-ms :failures n}; 0 if never polled."
  [repo-cfg {:keys [at failures]} now-ms]
  (if at
    (max 0 (- (+ at (or (backoff-snooze-ms failures)
                        (* 60000 (:poll-interval-min repo-cfg 5))))
              now-ms))
    0))

(defn- poll-watched!
  "Poll one repo in watch mode; returns its new watch record."
  [{:keys [owner repo] :as repo-cfg} {:keys [failures] :or {failures 0}}]
  (let [failures (if (try-poll-repo! repo-cfg) 0 (inc failures))]
    (when-let [snooze (backoff-snooze-ms failures)]
      (log/warn (format "[%s/%s] %d consecutive failures; backing off for %d min"
                        owner repo failures (quot snooze 60000))))
    {:at (System/currentTimeMillis) :failures failures}))

(defn- watch-loop
  "Poll each repo that is due, then sleep until the next one is, within
  [5s, 60s].  Runs forever."
  [repos]
  (loop [records {}]            ; list-id -> {:at epoch-ms :failures n}
    (let [now     (System/currentTimeMillis)
          records (reduce (fn [records {:keys [list-id] :as repo-cfg}]
                            (cond-> records
                              (zero? (ms-until-due repo-cfg (records list-id) now))
                              (update list-id #(poll-watched! repo-cfg %))))
                          records repos)
          now     (System/currentTimeMillis)
          wait    (apply min 60000
                         (map #(ms-until-due % (records (:list-id %)) now) repos))]
      (Thread/sleep (max 5000 wait))
      (recur records))))

(defn cmd-watch [opts]
  (let [repos    (:repos (load-and-validate-config! (:config opts)))
        maildirs (distinct (map :maildir repos))
        ;; One lock per distinct Maildir, held until the process ends.
        locks    (try (mapv acquire-lock! maildirs)
                      (catch Exception e
                        (die! (str "Could not lock Maildir: " (.getMessage e)))))]
    (log/info "Watch mode: polling" (count repos)
              "repo(s) into" (str/join ", " maildirs) "; ctrl-c to exit")
    (try (watch-loop repos)
         (finally (run! #(.close ^FileChannel %) locks)))))

;; ===========================================================================
;; Entry point
;; ===========================================================================

(defn parse-args
  "=> {:command :config :args}.  --config without a value keeps the
  default."
  [args]
  (loop [[arg & more] args
         opts {:command nil :config "./forge2mail.edn" :args []}]
    (cond
      (nil? arg)         opts
      (= arg "--config") (recur (rest more)
                                (cond-> opts (first more) (assoc :config (first more))))
      (:command opts)    (recur more (update opts :args conj arg))
      :else              (recur more (assoc opts :command arg)))))

(defn usage []
  (binding [*out* *err*]
    (println "Usage: forge2mail <command> [--config <path>]

Commands:
  test-config  Validate the config file
  poll         One-shot poll of all configured repos
  watch        Long-running poll loop

Default config path: ./forge2mail.edn")))

(defn -main [& args]
  (let [opts (parse-args args)]
    (case (if (seq (:args opts)) nil (:command opts))
      "test-config" (cmd-test-config opts)
      "poll"        (cmd-poll opts)
      "watch"       (cmd-watch opts)
      (do (usage) (System/exit 1)))))

;; Dispatch only when run as a script: loading the file has no side
;; effect.
(when (= *file* (System/getProperty "babashka.file"))
  (apply -main *command-line-args*))
