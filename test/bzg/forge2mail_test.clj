(ns bzg.forge2mail-test
  "Offline tests for forge2mail: pure helpers, Maildir and lock
  mechanics, and both backends against stubbed HTTP responses."
  (:require [babashka.fs :as fs]
            [babashka.http-client :as http]
            [bzg.forge2mail :as f2m]
            [cheshire.core :as json]
            [clojure.string :as str]
            [clojure.test :as test :refer [deftest is testing]]
            [taoensso.timbre :as log]))

;; Private helpers under test
(def ^:private http-body             #'f2m/http-body)
(def ^:private fj-paginate           #'f2m/fj-paginate)
(def ^:private event->command        #'f2m/event->command)
(def ^:private compute-new-watermark #'f2m/compute-new-watermark)
(def ^:private poll-repo!            #'f2m/poll-repo!)
(def ^:private ms-until-due          #'f2m/ms-until-due)

(def ^:private github {:id-prefix "github" :host "github.com"
                       :noreply-host "users.noreply.github.com"
                       :bot-suffix "[bot]"})

(defn- octets [^String s] (count (.getBytes s "UTF-8")))

(defn- tmp-dir [] (str (fs/create-temp-dir {:prefix "forge2mail-test-"})))

(defn- headers
  "Unfolded headers of a synthesized mail, as a name => value map."
  [mail]
  (let [[head] (str/split (force (:content mail)) #"\n\n" 2)]
    (into {} (map #(vec (rest (re-matches #"(?s)([^:]+): (.*)" %))))
          (str/split head #"\n(?![ \t])"))))

(defn- body [mail]
  (second (str/split (force (:content mail)) #"\n\n" 2)))

;; ---------------------------------------------------------------------------
;; Encoding, authors
;; ---------------------------------------------------------------------------

(deftest encoding
  (is (= "plain ascii" (f2m/rfc2047-encode-folded "plain ascii")))
  (is (= "Re: =?UTF-8?Q?h=C3=A9_=3D=3F=5F?=" (f2m/rfc2047-encode-subject-folded "Re: hé =?_"))
      "the reply prefix of a subject stays in clear")
  (testing "long values, even ASCII ones, fold into encoded-words of at most 75 octets"
    (doseq [long-value [(apply str (repeat 40 "日本💥")) (apply str (repeat 1200 "a"))]]
      (let [words (str/split (f2m/rfc2047-encode-subject-folded long-value) #"\n ")]
        (is (< 1 (count words)))
        (is (every? #(re-matches #"=\?UTF-8\?Q\?[^? ]{1,63}\?=" %) words)))))
  (testing "bodies: LF line endings, lines of at most 998 octets"
    (is (= "a\nb\nc" (f2m/wrap-body "a\r\nb\rc")))
    (let [emojis (apply str (repeat 400 "💥"))
          lines  (str/split-lines (f2m/wrap-body (str emojis "\n" (apply str (repeat 500 "ab ")))))]
      (is (every? #(<= (octets %) 998) lines))
      (is (= emojis (apply str (take-while #(str/starts-with? % "💥") lines)))
          "surrogate pairs are never split"))
    (is (= [998 998 4] (map count (str/split-lines (f2m/wrap-body (apply str (repeat 2000 "a"))))))
        "a spaceless line is cut as late as possible")))

(deftest authors
  (let [from #(f2m/from-header github {:login %1 :name %2})]
    (is (= "Alice Wong <alice@users.noreply.github.com>" (from "alice" "Alice Wong")))
    (is (= "alice <alice@users.noreply.github.com>" (from "alice" ""))
        "the display name falls back to the login")
    (is (= "ghost <ghost@users.noreply.github.com>" (f2m/from-header github nil))
        "then to ghost")
    (testing "RFC 5322 specials are quoted, in the name and in the address"
      (is (= "\"Doe, John\" <jd@users.noreply.github.com>" (from "jd" "Doe, John")))
      (is (= "\"dependabot [bot]\" <\"dependabot[bot]\"@users.noreply.github.com>"
             (from "dependabot[bot]" "dependabot"))))
    (testing "the specials of a non-ASCII name stay inside the encoded-words"
      (let [header (from "mallory" "Zoé, \"x\" (y) <bzg@users.noreply.github.com>")]
        (is (= (str "=?UTF-8?Q?Zo=C3=A9=2C_=22x=22_=28y=29_"
                    "=3Cbzg=40users=2Enoreply=2Egithub=2Ecom=3E?="
                    " <mallory@users.noreply.github.com>")
               (str/replace header "?=\n =?UTF-8?Q?" "")))
        (is (every? #(<= (count %) 75) (str/split header #"\n? ")))))))

;; ---------------------------------------------------------------------------
;; Synthesis, mappings, watermark
;; ---------------------------------------------------------------------------

(def ^:private repo-cfg
  {:owner "o" :repo "r" :list-id "r.o.github.local" :pr-tag "PR"
   :label-mapping {"bug" "BUG"}})

(def ^:private issue
  {:node-id "I_1" :title "[x] Crash" :body "Hello" :created-at "2026-05-02T10:00:00Z"
   :author {:login "alice" :name "Alice"} :labels ["bug"]
   :url "https://github.com/o/r/issues/1"})

(deftest synthesis
  (let [root (f2m/synth-issue repo-cfg issue)
        h    (headers root)]
    (is (= "[BUG] Crash" (:subject root) (h "Subject")) "our tag replaces the author's")
    (is (= "<github-issue-I_1@github.com>" (:message-id root) (h "Message-Id")))
    (is (= "<r.o.github.local>" (h "List-Id") (h "To")))
    (is (= "Sat, 02 May 2026 10:00:00 +0000" (h "Date")))
    (is (= "<https://github.com/o/r/issues/1>" (h "Archived-At")))
    (is (= "Hello\n\n-- \nhttps://github.com/o/r/issues/1\n" (body root)))
    (is (re-matches #"1777716000\.[0-9a-f]{16}\.myhost"
                    (f2m/maildir-filename (:created-at root) (:message-id root) "myhost")))
    (testing "comments and events thread under the root"
      (let [parent {:parent-message-id (:message-id root)
                    :parent-subject    (:subject root)
                    :parent-url        (:url issue)}
            c (f2m/synth-comment repo-cfg
                                 (merge parent {:node-id "IC_1" :body "ok" :comment-id 9
                                                :created-at "2026-05-02T11:00:00Z"}))
            e (f2m/synth-event repo-cfg
                               (merge parent {:node-id "CE_1" :command "!Closed."
                                              :event-type :label-added/acked
                                              :created-at "2026-05-02T12:00:00Z"}))]
        (is (= "Re: [BUG] Crash" (:subject c) (:subject e)))
        (is (= (:message-id root) ((headers c) "In-Reply-To") ((headers e) "References")))
        (is (= "<https://github.com/o/r/issues/1#issuecomment-9>" ((headers c) "Archived-At")))
        (is (= "label-added/acked" ((headers e) "X-GitHub-Event")))
        (is (str/starts-with? (body e) "!Closed.\n")))))
  (testing "a title cannot inject a header"
    (let [h (headers (f2m/synth-issue repo-cfg (assoc issue :title "x\r\nX-Evil: 1")))]
      (is (= "[BUG] x X-Evil: 1" (h "Subject")))
      (is (nil? (h "X-Evil")))))
  (testing "pull requests"
    (let [fetched (atom 0)
          pr      (f2m/synth-pr repo-cfg
                                (assoc issue :body ""
                                       :patch-content (delay (swap! fetched inc) "DIFF")))]
      (is (= "[PR] Crash" (:subject pr)))
      (is (= "[PR]" (:subject (f2m/synth-pr repo-cfg (assoc issue :title "[WIP]"))))
          "no trailing space when the title was only tags")
      (is (zero? @fetched) "the patch is not fetched until the content is needed")
      (is (= "DIFF\n\n-- \nhttps://github.com/o/r/issues/1\n" (body pr))))))

(deftest mappings
  (let [repo    {:owner "o" :repo "r" :list-id "l"}
        event   (fn [cfg raw-type extra]
                  (event->command (:event-mapping cfg) github
                                  (merge {:event-id "E" :raw-type raw-type} extra)))
        command (comp :command event)
        pr-subject #(:subject (f2m/synth-pr % (assoc issue :title "T")))]
    (testing "without mappings, a repo speaks BONE's default vocabulary"
      (let [cfg (f2m/normalize-repo-config nil repo)]
        (is (= "BUG" (f2m/derive-tag cfg nil ["x" "bug"]) (f2m/derive-tag cfg "Bug" [])))
        (is (= "TODO" (f2m/derive-tag cfg "Task" ["bug"])) "the type wins over the labels")
        (is (nil? (f2m/derive-tag cfg "Other" ["x"])))
        (is (= "[PATCH] T" (pr-subject cfg)))
        (is (= ["!Closed." "!Applied." "!Not closed."]
               (map #(command cfg % {}) [:closed :merged :reopened])))
        (is (= "!Owned-by: bob@users.noreply.github.com"
               (command cfg :assigned {:assignee {:login "bob"}})))
        (is (= "!Owned-by: ghost@users.noreply.github.com" (command cfg :assigned {}))
            "an unknown assignee is still expanded")))
    (testing "a mapping set by hand replaces its default"
      (let [cfg (f2m/normalize-repo-config
                 nil (merge repo {:pr-tag "PR" :label-mapping {"bug" "DEFECT"}
                                  :event-mapping {:label-added/good-first-issue "!Easy."}}))]
        (is (= "DEFECT" (f2m/derive-tag cfg nil ["bug"])))
        (is (nil? (f2m/derive-tag cfg nil ["enhancement"])))
        (is (= "BUG" (f2m/derive-tag cfg "Bug" [])) "untouched keys keep their default")
        (is (= "[PR] T" (pr-subject cfg)))
        (is (nil? (event cfg :closed {})) "no rule, no mail")
        (is (= :label-added/good-first-issue
               (:event-type (event cfg :labeled {:label "Good First Issue"}))))
        (is (nil? (event cfg :labeled {:label "other"})))))))

(deftest watermark
  (let [at    #(hash-map :updated-at %)
        start "2026-01-10T00:05:00Z"
        wm    #(compute-new-watermark %1 start %2 %3)]
    (is (= "2026-01-02T00:00:00Z"
           (wm nil [(at "2026-01-03T00:00:00Z")] [(at "2026-01-02T00:00:00Z")]))
        "the min of both sides")
    (is (= "2026-01-03T00:00:00Z" (wm "2026-01-01T00:00:00Z" [(at "2026-01-03T00:00:00Z")] []))
        "an empty side does not hold the watermark back")
    (is (= "2026-01-09T00:00:00Z"
           (wm "2026-01-01T00:00:00Z" [(at "2026-01-01T00:00:00Z")] [(at "2026-01-09T00:00:00Z")]))
        "nor does a side only holding the item at the watermark")
    (is (= "2026-01-10T00:00:00Z"
           (wm "2026-01-01T00:00:00Z" [] [])
           (wm "2026-01-03T00:00:00Z" [(at "2026-01-03T00:00:00Z")] [(at "2026-01-03T00:00:00Z")]))
        "both sides quiet: the fetch time, minus a margin for clock skew")
    (is (= "2026-01-11T00:00:00Z" (wm "2026-01-11T00:00:00Z" [] []))
        "never backwards")))

;; ---------------------------------------------------------------------------
;; Config
;; ---------------------------------------------------------------------------

(deftest config
  (testing "repo URLs"
    (is (= {:host "github.com" :owner "orgmode" :repo "org-mode" :provider :github}
           (f2m/parse-repo-url "https://GitHub.com/orgmode/org-mode.git")))
    (is (= {:host "gitlab.com" :owner "a/b" :repo "c" :provider :gitlab}
           (f2m/parse-repo-url "https://gitlab.com/a/b/c/")))
    (is (= {:host "example.org" :owner "a" :repo "b"}
           (f2m/parse-repo-url "https://example.org/a/b")))
    (is (thrown? clojure.lang.ExceptionInfo (f2m/parse-repo-url "https://github.com/solo")))
    (is (thrown? clojure.lang.ExceptionInfo (f2m/parse-repo-url "https://github.com/o/r/issues"))
        "only GitLab nests")
    (is (= [:forgejo :sourcehut]
           (map f2m/provider-from-host ["git.forgejo.example" "todo.sr.ht"]))))
  (testing "explicit keys win over the URL, :maildir falls back to the shared one"
    (is (= {:url "https://codeberg.org/a/b" :host "codeberg.org" :owner "a" :repo "x"
            :provider :forgejo :maildir "/tmp/m"}
           (apply dissoc
                  (f2m/normalize-repo-config "/tmp/m" {:url "https://codeberg.org/a/b"
                                                       :repo "x"})
                  (keys f2m/bone-defaults))))
    (is (not (contains? (f2m/normalize-repo-config nil {:owner "o" :repo "r"}) :maildir))))
  (let [path (str (tmp-dir) "/config.edn")]
    (spit path (pr-str {:output-maildir "/tmp/m/./"
                        :repos [{:url "https://codeberg.org/a/b" :list-id "l1"}
                                {:url "https://codeberg.org/c/d" :list-id "l2"
                                 :maildir "/tmp/own/"}]}))
    (is (= ["/tmp/m" "/tmp/own"] (map :maildir (:repos (f2m/load-config path))))
        "Maildir paths are made absolute and normalized"))
  (testing "command line"
    (is (= {:command "poll" :config "x.edn" :args ["a"]}
           (f2m/parse-args ["poll" "--config" "x.edn" "a"])))
    (is (= {:command nil :config "./forge2mail.edn" :args []}
           (f2m/parse-args ["--config"])))))

(deftest validation
  (testing "shape"
    (let [repo   {:owner "o" :repo "r" :list-id "l"}
          errors #(f2m/shape-errors {:repos [(merge repo %)]})]
      (is (empty? (errors {:initial-fetch {:days 7} :event-mapping {:closed "!Closed."}
                           :provider :forgejo :poll-interval-min 5})))
      (is (= ["The config must be a map"] (f2m/shape-errors [])))
      (is (= [":repos must be a non-empty vector"] (f2m/shape-errors {:repos []})))
      (is (= [":output-maildir must be a non-blank string"]
             (f2m/shape-errors {:output-maildir " " :repos [repo]})))
      (is (= ["Repo #1: :list-id must be a non-blank string"]
             (f2m/shape-errors {:repos [(dissoc repo :list-id)]})))
      (doseq [bad [{:poll-interval-min 0} {:initial-fetch :some} {:initial-fetch {:days 0}}
                   {:provider :bitbucket} {:label-mapping {:bug "BUG"}}
                   {:event-mapping {"closed" "!Closed."}} {:host nil}]]
        (is (= 1 (count (errors bad))) (pr-str bad)))))
  (testing "runtime"
    (let [errors (fn [output-maildir & repos]
                   (f2m/validate-runtime
                    {:repos (mapv #(f2m/normalize-repo-config output-maildir %) repos)}
                    {"SET" "token" "UNSET" ""}))
          repo   (fn [url list-id & kvs]
                   (merge {:url url :list-id list-id} (apply hash-map kvs)))]
      (is (empty? (errors "/tmp/m"
                          (repo "https://codeberg.org/a/b" "l1")
                          (repo "https://github.com/c/d" "l2" :token-env "SET"))))
      (doseq [[error repos]
              {"share the state file"     [(repo "https://codeberg.org/a-b/c" "l1")
                                           (repo "https://codeberg.org/a/b-c" "l2")]
               "Duplicate :list-id"       [(repo "https://codeberg.org/a/b" "l")
                                           (repo "https://codeberg.org/c/d" "l")]
               "cannot deduce provider"   [(repo "https://example.org/a/b" "l")]
               "not implemented"          [(repo "https://gitlab.com/a/b" "l")]
               ":token-env is required"   [(repo "https://github.com/a/b" "l")]
               "env var UNSET not set"    [(repo "https://github.com/a/b" "l" :token-env "UNSET")]}]
        (is (some #(str/includes? % error) (apply errors "/tmp/m" repos)) error))
      (is (some #(str/includes? % "no :maildir")
                (errors nil (repo "https://codeberg.org/a/b" "l")))))))

;; ---------------------------------------------------------------------------
;; Maildir, lock, watch scheduling
;; ---------------------------------------------------------------------------

(deftest maildir-and-lock
  (let [dir  (tmp-dir)
        mail {:created-at "2026-05-02T10:00:00Z" :message-id "<m@x>"
              :content (delay "data")}
        file (f2m/maildir-filename (:created-at mail) (:message-id mail) @f2m/hostname)
        cur  #(f2m/snapshot-cur dir)]
    (f2m/ensure-maildir! dir)
    (is (= :written (f2m/write-eml! dir (cur) mail)))
    (is (= "data" (slurp (str dir "/new/" file))))
    (is (= :skipped (f2m/write-eml! dir (cur) mail)))
    (testing "a mail read by a MUA (moved to cur/ with flags) is not rewritten"
      (fs/move (str dir "/new/" file) (str dir "/cur/" file ":2,S"))
      (is (= :skipped
             (f2m/write-eml! dir (cur) (assoc mail :content (delay (throw (Exception. "forced"))))))
          "and its content is never computed")))
  (let [md   (str (tmp-dir) "/md")
        lock (f2m/acquire-lock! md)]
    (is (fs/exists? (f2m/lock-path md)) "the Maildir is created")
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"locked by another"
                          (f2m/acquire-lock! md)))
    (.close lock)
    (is (with-open [again (f2m/acquire-lock! md)] (.isOpen again))
        "a released lock can be taken again")))

(deftest watch-scheduling
  (let [cfg {:poll-interval-min 10}]
    (is (zero? (ms-until-due cfg nil 0)) "never polled")
    (is (= 540000 (ms-until-due cfg {:at 0 :failures 0} 60000)))
    (is (= 3600000 (ms-until-due cfg {:at 0 :failures 5} 0)) "circuit breaker: 1h")
    (is (= 86400000 (ms-until-due cfg {:at 0 :failures 50} 0)) "capped at 24h")))

;; ---------------------------------------------------------------------------
;; HTTP and backends (stubbed)
;; ---------------------------------------------------------------------------

(defn- responses
  "A request thunk answering with each of RS in turn (throwing those
  that are exceptions)."
  [& rs]
  (let [queue (atom rs)]
    #(let [[r] (first (swap-vals! queue rest))]
       (if (instance? Exception r) (throw r) r))))

(deftest http-layer
  (let [busy {:status 503 :headers {"retry-after" "0"}}]
    (is (= "ok" (http-body "t" (responses busy busy {:status 200 :body "ok"}))))
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"HTTP 503"
                          (http-body "t" (responses busy busy busy busy)))
        "gives up after max-retries")
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"HTTP 404 \(not found\)"
                          (http-body "t" (responses {:status 404}
                                                    {:status 200 :body "never"})))
        "a plain 4xx is not retried")
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"HTTP 429 \(rate limited\)"
                          (http-body "t" (responses {:status 429 :headers {"retry-after" "3600"}}
                                                    {:status 200 :body "never"})))
        "a Retry-After beyond the cap fails at once"))
  (let [opts (atom [])]
    (with-redefs [http/get  (fn [_ o] (swap! opts conj o) {:status 200 :body "[]"})
                  http/post (fn [_ o] (swap! opts conj o) {:status 200 :body "{\"data\":{}}"})]
      (#'f2m/fj-get nil "u" {})
      (#'f2m/gh-graphql "t" "q" {})
      (#'f2m/fetch-patch {:provider :github} "t" "u"))
    (is (= [true true true] (map #(pos-int? (:timeout %)) @opts))
        "every request has a timeout"))
  (testing "Forgejo pagination"
    (with-redefs [f2m/fj-get (fn [_token _url {:keys [page]}]
                               ({1 [{:id 1} {:id 2}] 2 [{:id 3}]} page))]
      (is (= [1 2 3] (map :id (fj-paginate nil "u" {})))
          "a short page is not the last one"))
    (with-redefs [f2m/fj-get (fn [& _] [{:id 1}])]
      (is (= [1] (map :id (fj-paginate nil "u" {})))
          "an endpoint ignoring `page` does not loop forever"))))

(defn- forgejo-stub
  "http/get stub for one issue (#1, two comments, closed) and one PR (#2)."
  [calls]
  (fn [url {:keys [query-params]}]
    (swap! calls conj url)
    (let [user  {:login "u" :full_name ""}
          page1 (= 1 (:page query-params))
          json  (fn [data] {:status 200 :body (json/generate-string data)})]
      (cond
        (str/ends-with? url ".patch") {:status 200 :body "DIFF"}
        (not page1)                   (json nil)
        (str/ends-with? url "/issues")
        (json [{:id 10 :number 1 :title "Bug" :body "b" :user user :labels [{:name "bug"}]
                :created_at "2026-01-01T10:00:00+02:00" :updated_at "2026-01-03T10:00:00+02:00"}
               {:id 20 :number 2 :title "Fix" :body "" :user user :pull_request {}
                :created_at "2026-01-02T10:00:00+02:00" :updated_at "2026-01-02T12:00:00+02:00"}])
        (str/ends-with? url "/1/timeline")
        (json [{:id 11 :type "comment" :body "c1" :user user :created_at "2026-01-01T11:00:00+02:00"}
               {:id 12 :type "close" :user user :created_at "2026-01-01T12:00:00+02:00"}
               {:id 13 :type "comment" :body "c2" :user user :created_at "2026-01-01T13:00:00+02:00"}
               {:id 14 :type "change_title" :user user :created_at "2026-01-01T14:00:00+02:00"}
               {:id 15 :type "label" :body "1" :label {:name "bug"} :user user
                :created_at "2026-01-01T15:00:00+02:00"}
               {:id 16 :type "label" :body "" :label {:name "bug"} :user user
                :created_at "2026-01-01T16:00:00+02:00"}])
        :else (json [])))))

(deftest forgejo-backend
  (let [repo  {:provider :forgejo :host "codeberg.org" :owner "o" :repo "r"
               :list-id "r.o.codeberg.local"}
        cfg   #(f2m/normalize-repo-config nil (merge repo {:maildir (tmp-dir)} %))
        mails #(map (comp slurp str) (fs/list-dir (str (:maildir %) "/new")))
        calls (atom [])
        stub  (forgejo-stub calls)]
    (testing ":initial-fetch :none only seeds the watermark"
      (let [cfg (cfg {})]
        (with-redefs [http/get stub]
          (is (= {:written 0 :skipped 0} (poll-repo! cfg))))
        (is (= {:wm-graphql "2026-01-03T08:00:00Z"} (f2m/read-state cfg)))
        (is (empty? (mails cfg)))))
    (testing "a full poll"
      (let [cfg (cfg {:initial-fetch :all
                      :event-mapping {:closed "!Closed." :label-added/bug "!Bug."}})]
        (with-redefs [http/get stub]
          (is (= {:written 6 :skipped 0} (poll-repo! cfg))
              "issue + 2 comments + close event + label added (not removed), PR")
          (is (= {:wm-graphql "2026-01-02T10:00:00Z"} (f2m/read-state cfg))
              "watermark in UTC: min of the issue and PR sides")
          (let [mails (mails cfg)]
            (is (some #(str/includes? % "Subject: [PATCH] Fix") mails))
            (is (some #(str/includes? % "\nDIFF\n") mails))
            (is (some #(str/includes? % "Message-Id: <forgejo-comment-13@codeberg.org>") mails))
            (is (some #(str/includes? % "Message-Id: <forgejo-event-15@codeberg.org>") mails))
            (is (not-any? #(str/includes? % "forgejo-event-16@") mails) "label removal")
            (is (every? #(str/includes? % "From: u <u@noreply.codeberg.org>") mails)))
          (reset! calls [])
          (is (= {:written 0 :skipped 6} (poll-repo! cfg)) "idempotent")
          (is (not-any? #(str/ends-with? % ".patch") @calls)
              "the patch of a PR already in the Maildir is not fetched again"))))
    (testing "patch failures"
      (let [cfg      (cfg {:initial-fetch :all :event-mapping {}})
            patch-as (fn [response]
                       (fn [url opts]
                         (if (str/ends-with? url ".patch") response (stub url opts))))]
        (with-redefs [http/get (patch-as {:status 503 :headers {"retry-after" "0"}})]
          (is (thrown-with-msg? clojure.lang.ExceptionInfo #"HTTP 503" (poll-repo! cfg))
              "a transient failure fails the poll")
          (is (= {} (f2m/read-state cfg)) "so the watermark does not move"))
        (with-redefs [http/get (patch-as {:status 404})]
          (is (= {:written 1 :skipped 3} (poll-repo! cfg))
              "the PR is written on a definite 404")
          (is (some #(str/includes? % "Subject: [PATCH] Fix\n") (mails cfg)))
          (is (not-any? #(str/includes? % "DIFF") (mails cfg)) "without its diff"))))))

(defn- github-stub
  "http/post stub: one issue whose comments overflow onto a second
  page, and one PR.  Records the query kinds in CALLS."
  [calls]
  (let [actor {:login "al" :name "Al"}
        conn  (fn [more? nodes] {:pageInfo {:hasNextPage more? :endCursor "c1"} :nodes nodes})
        cmt   (fn [i] {:id (str "IC_" i) :databaseId i :body (str "comment " i)
                       :createdAt "2026-01-01T01:00:00Z" :author actor})
        item  (fn [pr? id more?]
                {:id id :number 1 :title "T" :body "B" :author actor
                 :createdAt "2026-01-01T00:00:00Z" :updatedAt "2026-01-05T00:00:00Z"
                 :url (str "https://github.com/o/r/" (if pr? "pull" "issues") "/1")
                 :labels {:nodes []}
                 :comments (conn more? [(cmt (if pr? 3 1))])
                 :timelineItems (conn false [{:__typename "ClosedEvent" :id (str "CE_" id)
                                              :createdAt "2026-01-02T00:00:00Z" :actor actor}])})]
    (fn [_url {:keys [body]}]
      (let [{:keys [query variables]} (json/parse-string body true)
            pr?  (boolean (re-find #"pullRequests\(|on PullRequest" query))
            data (if (:id variables)
                   {:node {:comments (conn false [(cmt 2)])}}
                   {:repository {(if pr? :pullRequests :issues)
                                 (conn false [(item pr? (if pr? "PR_1" "I_1") (not pr?))])}})]
        (swap! calls conj [(if pr? :pr :issue) (if (:id variables) :page :list)])
        {:status 200 :body (json/generate-string {:data data})}))))

(deftest github-backend
  (let [dir   (tmp-dir)
        calls (atom [])
        cfg   (f2m/normalize-repo-config
               nil {:owner "o" :repo "r" :list-id "r.o.github.local" :maildir dir
                    :token-env "HOME" :initial-fetch :all
                    :event-mapping {:closed "!Closed."}})]
    (with-redefs [http/post (github-stub calls)
                  http/get  (fn [url {:keys [headers]}]
                              (swap! calls conj [url headers])
                              {:status 200 :body "DIFF"})]
      (is (= {:written 7 :skipped 0} (poll-repo! cfg))
          "issue + 2 comments + event, PR + comment + event")
      (is (= [[:issue :list] [:issue :page] [:pr :list]
              "https://api.github.com/repos/o/r/pulls/1"]
             (map #(if (string? (first %)) (first %) %) @calls)))
      (is (= {"Accept" "application/vnd.github.patch" "Authorization" true}
             (-> (last @calls) second
                 (select-keys ["Accept" "Authorization"])
                 (update "Authorization" #(str/starts-with? % "Bearer "))))
          "the patch is fetched from the API, with the token")
      (is (= {:wm-graphql "2026-01-05T00:00:00Z"} (f2m/read-state cfg)))
      (is (= {:written 0 :skipped 7} (poll-repo! cfg)) "idempotent"))))

(defn test-all []
  (log/set-min-level! :fatal)
  (let [{:keys [fail error]} (test/run-tests 'bzg.forge2mail-test)]
    (when (pos? (+ fail error))
      (System/exit 1))))
