// Vergo tour: one scrolling page. Recorded results come from data/bundle.json.
// The certificate checker in this process is the live part.
package main

import (
	"context"
	_ "embed"
	"encoding/hex"
	"encoding/json"
	"html/template"
	"log"
	"net/http"
	"net/url"
	"os"
	"os/signal"
	"strconv"
	"strings"
	"syscall"
	"time"

	"github.com/nickethier/vergo/experiments/tour/artifact/certificate"
	"github.com/nickethier/vergo/experiments/tour/artifact/logic"
	"miren.dev/proof/constrain"
)

//go:embed style.css
var css []byte

//go:embed data/bundle.json
var bundleJSON []byte

type excerpt struct {
	ID         string `json:"id"`
	File       string `json:"file"`
	Text       string `json:"text"`
	URL        string `json:"url"`
	FileSHA256 string `json:"file_sha256"`
	Commit     string `json:"commit"`
	StartLine  int    `json:"start_line"`
	EndLine    int    `json:"end_line"`
}

type run struct {
	Command  string `json:"command"`
	Platform string `json:"platform"`
	Stdout   string `json:"stdout"`
	Stderr   string `json:"stderr"`
	Want     string `json:"want"`
	Exit     int    `json:"exit"`
}

type check struct {
	Target      string `json:"target"`
	Platform    string `json:"platform"`
	Status      string `json:"status"`
	Translation string `json:"translation"`
	Property    string `json:"property"`
}

type proofCase struct {
	Name    string  `json:"name"`
	Func    string  `json:"func"`
	Source  string  `json:"source"`
	Changed string  `json:"changed"`
	Mutant  bool    `json:"mutant"`
	Checks  []check `json:"checks"`
	GoTest  run     `json:"go_test"`
	Verify  run     `json:"verify"`
}

type step struct {
	Index    int    `json:"index"`
	High     int    `json:"high"`
	Writes   int    `json:"writes"`
	Rejected int    `json:"rejected"`
	Epoch    int    `json:"epoch"`
	A        int    `json:"a"`
	B        int    `json:"b"`
	Now      int    `json:"now"`
	Action   string `json:"action"`
	Pick     string `json:"pick"`
	Note     string `json:"note"`
}

type traceView struct {
	Label     string `json:"label"`
	Kind      string `json:"kind"`
	ITF       string `json:"itf"`
	Steps     []step `json:"steps"`
	Replay    run    `json:"replay"`
	FirstDiff int    `json:"first_diff"`
	ModelOnly bool   `json:"model_only"`
}

type certStep struct {
	Index int    `json:"index"`
	Tag   string `json:"tag"`
	Words string `json:"words"`
	A     uint32 `json:"a"`
	B     uint32 `json:"b"`
}

type malformed struct {
	Name          string `json:"name"`
	Hex           string `json:"hex"`
	ObligationHex string `json:"obligation_hex"`
	WantErr       string `json:"want_err"`
}

type prStatus struct {
	Stage   string `json:"stage"`
	Title   string `json:"title"`
	State   string `json:"state"`
	URL     string `json:"url"`
	Summary string `json:"summary"`
	Number  int    `json:"number"`
	Live    bool   `json:"live"`
}

type bundle struct {
	Commit      string            `json:"commit"`
	Repo        string            `json:"repo"`
	GeneratedAt string            `json:"generated_at"`
	Guarantees  string            `json:"guarantees"`
	Tools       map[string]string `json:"tools"`
	WAL         struct {
		Proved bool              `json:"proved"`
		Choice string            `json:"choice"`
		Amd64  map[string]string `json:"amd64"`
		I386   map[string]string `json:"i386"`
	} `json:"wal"`
	Refund struct {
		WrapSource  string `json:"wrap_source"`
		FixedSource string `json:"fixed_source"`
		Rule        string `json:"rule"`
		WrapTry     run    `json:"wrap_try"`
		FixedVerify run    `json:"fixed_verify"`
		WrapTests   run    `json:"wrap_tests"`
		FixedTests  run    `json:"fixed_tests"`
	} `json:"refund"`
	Pipeline struct {
		ExtractJSON string `json:"extract_json"`
		EmitLean    string `json:"emit_lean"`
	} `json:"pipeline"`
	Proofs struct {
		AcceptContract string      `json:"accept_contract"`
		NextContract   string      `json:"next_contract"`
		AcceptProof    string      `json:"accept_proof"`
		Cases          []proofCase `json:"cases"`
	} `json:"proofs"`
	Messages struct {
		Schedule   []string  `json:"schedule"`
		Original   traceView `json:"original"`
		BuggyModel traceView `json:"buggy_model"`
		BuggyGo    traceView `json:"buggy_go"`
		Recovery   traceView `json:"recovery"`
		FirstDiff  int       `json:"first_diff"`
	} `json:"messages"`
	Checker struct {
		Example        string      `json:"example"`
		ObligationHex  string      `json:"obligation_hex"`
		ObligationNote string      `json:"obligation_note"`
		CertHex        string      `json:"cert_hex"`
		DamagedHex     string      `json:"damaged_hex"`
		DamageNote     string      `json:"damage_note"`
		Steps          []certStep  `json:"steps"`
		Malformed      []malformed `json:"malformed"`
	} `json:"checker"`
	NTrack struct {
		CheckedAt string     `json:"checked_at"`
		Stages    []prStatus `json:"stages"`
	} `json:"ntrack"`
	Contracts []prStatus `json:"modular_contracts"`
	Excerpts  []excerpt  `json:"excerpts"`
}

type pageData struct {
	B            bundle
	Refund       string
	Stage        string
	Fn           string
	Ver          string
	Res          string
	Step         int
	ShowRecovery bool
	ShowWAL      bool
	Cert         string
	ShowBytes    bool
	CheckWord    string
	CheckOK      bool
	CheckMsg     string
	CheckExplain string
	Checked      bool
	Excerpt      map[string]excerpt
	Proof        proofCase
	Trace        traceView
	Cur          step
	CommitShort  string
}

var (
	tour bundle
	page *template.Template
)

func main() {
	if err := json.Unmarshal(bundleJSON, &tour); err != nil {
		log.Fatal(err)
	}
	page = template.Must(template.New("page").Funcs(template.FuncMap{
		"short":     shortCommit,
		"add":       func(a, b int) int { return a + b },
		"sub":       func(a, b int) int { return a - b },
		"stepLabel": stepLabel,
	}).Parse(pageHTML))

	mux := http.NewServeMux()
	mux.HandleFunc("GET /{$}", index)
	mux.HandleFunc("GET /style.css", func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "text/css; charset=utf-8")
		w.Write(css)
	})
	mux.HandleFunc("POST /checker", checker)
	mux.HandleFunc("GET /checker", func(w http.ResponseWriter, r *http.Request) {
		http.Redirect(w, r, "/?cert="+url.QueryEscape(r.URL.Query().Get("cert"))+"#stop-5", http.StatusSeeOther)
	})

	port := os.Getenv("PORT")
	if port == "" {
		port = "8080"
	}
	srv := &http.Server{Addr: ":" + port, Handler: mux}
	go func() {
		c := make(chan os.Signal, 1)
		signal.Notify(c, syscall.SIGTERM, syscall.SIGINT)
		<-c
		ctx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
		defer cancel()
		srv.Shutdown(ctx)
	}()
	log.Printf("vergo tour listening on %s", srv.Addr)
	if err := srv.ListenAndServe(); err != http.ErrServerClosed {
		log.Fatal(err)
	}
}

func index(w http.ResponseWriter, r *http.Request) {
	q := r.URL.Query()
	d := pageData{
		B:            tour,
		Refund:       pick(q.Get("refund"), "wrap", "fixed"),
		Stage:        pick(q.Get("stage"), "go", "ssa", "lean", "result"),
		Fn:           pick(q.Get("fn"), "accept", "next"),
		Ver:          pick(q.Get("ver"), "orig", "bug"),
		Res:          pick(q.Get("res"), "orig", "bug"),
		ShowRecovery: q.Get("recovery") == "1",
		ShowWAL:      q.Get("wal") == "1",
		Cert:         q.Get("cert"),
		ShowBytes:    q.Get("bytes") == "1",
		Excerpt:      map[string]excerpt{},
		CommitShort:  shortCommit(tour.Commit),
	}
	if d.Stage == "" {
		d.Stage = "go"
	}
	if d.Fn == "" {
		d.Fn = "accept"
	}
	if d.Ver == "" {
		d.Ver = "orig"
	}
	if d.Res == "" {
		d.Res = "orig"
	}
	for _, ex := range tour.Excerpts {
		d.Excerpt[ex.ID] = ex
	}
	d.Proof = findProof(d.Fn, d.Ver)
	if d.Res == "bug" {
		d.Trace = tour.Messages.BuggyGo
	} else {
		d.Trace = tour.Messages.Original
	}
	maxStep := 0
	if n := len(d.Trace.Steps); n > 0 {
		maxStep = n - 1
	}
	d.Step = clampStep(atoi(q.Get("step")), maxStep)
	if d.Step < len(d.Trace.Steps) {
		d.Cur = d.Trace.Steps[d.Step]
	}
	if d.Cert != "" {
		d.Checked = true
		d.CheckOK, d.CheckMsg = liveCheck(d.Cert)
		d.CheckExplain = checkExplain(d.Cert, d.CheckOK)
		if d.CheckOK {
			d.CheckWord = "accepted"
		} else {
			d.CheckWord = "rejected"
		}
	}
	w.Header().Set("Content-Type", "text/html; charset=utf-8")
	if err := page.Execute(w, d); err != nil {
		log.Print(err)
	}
}

func checker(w http.ResponseWriter, r *http.Request) {
	action := r.FormValue("action")
	cert := "valid"
	switch action {
	case "damage":
		cert = "damaged"
	case "restore", "check":
		cert = "valid"
	default:
		if strings.HasPrefix(action, "malformed:") {
			cert = action
		}
	}
	http.Redirect(w, r, "/?cert="+url.QueryEscape(cert)+"#stop-5", http.StatusSeeOther)
}

func liveCheck(which string) (bool, string) {
	obHex := tour.Checker.ObligationHex
	certHex := tour.Checker.CertHex
	switch which {
	case "damaged":
		certHex = tour.Checker.DamagedHex
	case "valid", "check", "restore":
	default:
		name := strings.TrimPrefix(which, "malformed:")
		found := false
		for _, m := range tour.Checker.Malformed {
			if m.Name == name {
				obHex, certHex, found = m.ObligationHex, m.Hex, true
				break
			}
		}
		if !found {
			return false, "unknown certificate case"
		}
	}
	obWire, err := hex.DecodeString(obHex)
	if err != nil {
		return false, err.Error()
	}
	cert, err := hex.DecodeString(certHex)
	if err != nil {
		return false, err.Error()
	}
	ob, err := logic.Decode(obWire)
	if err != nil {
		return false, err.Error()
	}
	_, err = certificate.Check(context.Background(), ob, cert)
	if err != nil {
		return false, err.Error()
	}
	return true, "certificate accepted"
}

func findProof(fn, ver string) proofCase {
	wantMut := ver == "bug"
	wantFn := "Accept"
	if fn == "next" {
		wantFn = "Next"
	}
	for _, c := range tour.Proofs.Cases {
		if c.Func == wantFn && c.Mutant == wantMut {
			return c
		}
	}
	return proofCase{}
}

func pick(v string, allowed ...string) string {
	for _, a := range allowed {
		if v == a {
			return v
		}
	}
	if len(allowed) > 0 {
		return allowed[0]
	}
	return v
}

func atoi(s string) int {
	n, _ := strconv.Atoi(s)
	return n
}

func clampStep(n, max int) int {
	constrain.NoPanic()
	if max < 0 {
		return 0
	}
	if n < 0 {
		return 0
	}
	if n > max {
		return max
	}
	return n
}

func shortCommit(s string) string {
	constrain.NoPanic()
	if len(s) < 12 {
		return s
	}
	return s[:12]
}

func stepLabel(i int) string {
	constrain.NoPanic()
	switch i {
	case 0:
		return "init — resource starts empty (fence 0)"
	case 1:
		return "acquire a — A requests a lease (packet #1)"
	case 2:
		return "deliver #1 — issuer grants token 1 to A (packet #2)"
	case 3:
		return "deliver #2 — A receives token 1"
	case 4:
		return "write a — A sends write with token 1 (packet #3, delayed in network)"
	case 5:
		return "tick — clock advances to 1"
	case 6:
		return "tick — clock advances to 2; A's lease expires"
	case 7:
		return "acquire b — B requests a lease (packet #4)"
	case 8:
		return "deliver #4 — issuer grants token 2 to B (packet #5)"
	case 9:
		return "deliver #5 — B receives token 2"
	case 10:
		return "write b — B sends write with token 2 (packet #6)"
	case 11:
		return "deliver #6 — resource accepts B's write (fence becomes 2, writes 1)"
	case 12:
		return "deliver #3 — A's delayed write (token 1) finally arrives"
	default:
		return "step"
	}
}

func checkExplain(which string, ok bool) string {
	switch which {
	case "valid", "check", "restore":
		if ok {
			return "Both steps matched the obligation: step 0 canceled (x + y) - y to x, and step 1 concluded the equality holds."
		}
	case "damaged":
		return "Step 0's operand was altered, so rule 6 (cancel) no longer matches the recorded subtract and the checker rejected the proof."
	case "malformed:outside scope":
		return "Step 0 referenced an assumption index that does not exist (rule 1: assume)."
	case "malformed:wrong hypothesis":
		return "Every step was locally valid, but the last step did not prove the required conclusion."
	case "malformed:node as hypothesis":
		return "Step 0 passed an expression node where rule 1 (assume) requires a hypothesis index."
	case "malformed:holds as equality":
		return "Step 1 applied symmetry (rule 3) to a boolean fact instead of an equality."
	case "malformed:refl out of range":
		return "Step 0 passed an out-of-range node index to reflexivity (rule 2)."
	case "malformed:equality as holds":
		return "The final step derived an equality instead of a boolean fact for the conclusion."
	}
	return "The checker rejected this certificate."
}

const pageHTML = `<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>A tour of vergo</title>
<link rel="stylesheet" href="/style.css">
</head><body>
<main class="page wide">
<p class="eyebrow">a tour of vergo</p>
<h1>Verify what your agent wrote, <span class="accent">in Go.</span></h1>
<p class="lede">Your coding agent just wrote a distributed lease service in Go. The unit tests pass. How do you know an arithmetic edge case or a delayed write from an expired client can't corrupt your storage?</p>
<p>vergo proves properties of a Go function for every input using Lean, and tests a service's message ordering against a Quint model, without making you adopt a new language.</p>
<p class="row"><a class="btn" href="#stop-1">Start the tour</a> <a class="btn secondary" href="#stop-6">Try it on your code</a></p>
<p class="legend small">
<span class="prov"><i class="mark mark-main"></i>on main</span>
<span class="prov"><i class="mark mark-pr"></i>open PR</span>
<span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span>
<span class="prov"><i class="mark mark-live"></i>checked live in this page</span>
</p>
<p class="small muted">Start with a 60-second warm-up where go test passes and vergo catches a bug.</p>

<nav class="stops" aria-label="Stops">
<a href="#stop-1">1 Warm-up</a>
<a href="#stop-2">2 Pipeline</a>
<a href="#stop-3">3 Proofs</a>
<a href="#stop-4">4 Messages</a>
<a href="#stop-5">5 Checker</a>
<a href="#stop-6">6 Try it</a>
</nav>

<section id="stop-1" class="stack">
<p class="eyebrow">Stop 1 · warm-up</p>
<h2>A bug your unit tests miss</h2>
<p>Before we look at the lease service, take 60 seconds on a single Go function. Both versions of CanRefund below pass go test. Unit tests only check inputs someone thought to write down.</p>
<p>A Go rule is an ordinary function named RuleXxx in a _test.go file that returns true whenever your invariant holds. It imports nothing from vergo and does not touch go.mod. vergo try searches for an input that makes it return false; vergo verify tries to prove no such input exists.</p>
<div class="card split">
<div>
<p>Toggle the one-line return. The rule and unit tests stay unchanged.</p>
<p class="row">
<a class="btn {{if eq .Refund "wrap"}}{{else}}secondary{{end}}" href="/?refund=wrap#stop-1">Wrapping return (buggy)</a>
<a class="btn {{if eq .Refund "fixed"}}{{else}}secondary{{end}}" href="/?refund=fixed#stop-1">Fixed return</a>
</p>
</div>
<div>
{{if eq .Refund "wrap"}}
<pre>return <span class="changed">refunded+amount &lt;= paid</span></pre>
<p>go test: <span class="status ok"><i class="ring"></i>passed</span> <span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span></p>
<pre>{{.B.Refund.WrapTests.Stdout}}</pre>
<p>vergo try: <span class="status bad"><i class="ring"></i>broken</span> <span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span></p>
<pre>{{.B.Refund.WrapTry.Stdout}}</pre>
<p>refunded + amount overflows uint64 and wraps around to 0, so CanRefund approves a massive refund. Unit tests never tried amount = MaxUint64.</p>
{{else}}
<pre>return <span class="changed">refunded &lt;= paid &amp;&amp; amount &lt;= paid-refunded</span></pre>
<p>go test: <span class="status ok"><i class="ring"></i>passed</span> <span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span></p>
<pre>{{.B.Refund.FixedTests.Stdout}}</pre>
<p>vergo verify: <span class="status ok"><i class="ring"></i>proved</span> <span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span></p>
<pre>{{.B.Refund.FixedVerify.Stdout}}</pre>
<p>Comparing without adding eliminates the wraparound. The recorded verify proved RuleCanRefund on linux/amd64 for the modeled uint64 inputs.</p>
{{end}}
<details><summary>See RuleCanRefund and TestCanRefund</summary>
<p class="small">The if refunded &gt; paid { return true } guard excludes impossible starting states so the rule only checks valid payments.</p>
<pre>{{.B.Refund.Rule}}</pre>
</details>
</div>
</div>
<div class="trust-box small">
{{if eq .Refund "wrap"}}
<p><strong>Checked:</strong> vergo try found paid=1, refunded=1, amount=18446744073709551615, an input that breaks RuleCanRefund. go test still passed.</p>
<p><strong>Still trusted:</strong> That RuleCanRefund says what you meant, and that callers don't violate refunded &lt;= paid.</p>
{{else}}
<p><strong>Checked:</strong> CanRefund satisfies RuleCanRefund for every uint64 triple in vergo's model of Go, on the recorded linux/amd64 run.</p>
<p><strong>Still trusted:</strong> That RuleCanRefund says what you meant, and that callers don't violate refunded &lt;= paid.</p>
{{end}}
</div>
<p>You wrote zero Lean to get that proof. How did vergo turn ordinary Go into a mathematical proof? Let's follow a real infrastructure function through the pipeline.</p>
</section>

<hr class="rule">

<section id="stop-2" class="stack">
<p class="eyebrow">Stop 2 · pipeline</p>
<h2>How Go becomes a proof</h2>
<p>Now meet our running example: a distributed lease service (examples/distributed/fenced). An issuer hands out strictly increasing fencing tokens. A storage resource remembers the highest token it has seen and rejects writes with older tokens. Your agent wrote the pure decision functions, Accept and Next, in ordinary Go.</p>
<div class="diagram">
<div class="card"><p class="eyebrow">issuer</p><p>hands out token 1, then 2</p></div>
<div class="card"><p class="eyebrow">client A</p><p>holds token 1, write gets delayed</p></div>
<div class="card"><p class="eyebrow">client B</p><p>gets token 2 after A's lease expires</p></div>
<div class="card"><p class="eyebrow">resource</p><p>keeps highest token, rejects older writes</p></div>
</div>
<p>Step through the four stages vergo runs on kernel.Accept. Click a stage to inspect its real output.</p>
<div class="split">
<ol class="stages">
<li><a href="/?stage=go#stop-2" {{if eq .Stage "go"}}aria-current="true"{{end}}><span class="mono">1</span> Go source</a></li>
<li><a href="/?stage=ssa#stop-2" {{if eq .Stage "ssa"}}aria-current="true"{{end}}><span class="mono">2</span> Extracted form (SSA)</a></li>
<li><a href="/?stage=lean#stop-2" {{if eq .Stage "lean"}}aria-current="true"{{end}}><span class="mono">3</span> Lean model</a></li>
<li><a href="/?stage=result#stop-2" {{if eq .Stage "result"}}aria-current="true"{{end}}><span class="mono">4</span> Result (two separate claims)</a></li>
</ol>
<div class="card">
{{if eq .Stage "go"}}
<p>You write and review ordinary Go. Accept checks that a token is nonzero and at least as recent as the resource's high-water mark; Next advances an epoch without wrapping past MaxUint64.</p>
<p><span class="prov"><i class="mark mark-main"></i>on main</span></p>
<pre>{{(index .Excerpt "accept").Text}}
{{(index .Excerpt "next").Text}}
{{(index .Excerpt "protect-accept").Text}}</pre>
{{else if eq .Stage "ssa"}}
<p>vergo uses Go's own type checker and builds typed SSA (Static Single Assignment), the same simplified control-flow form the Go compiler uses, then lowers it to a small, explicit JSON IR so there is no ambiguity about types, branches, or integer widths.</p>
<p><span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span></p>
<pre>{{.B.Pipeline.ExtractJSON}}</pre>
{{else if eq .Stage "lean"}}
<p>From that IR, vergo emits an executable program in Lean 4, a proof assistant. You don't write this file; vergo generates it automatically so Lean can reason over all 2^128 pairs of (token, high) instead of sampling a few.</p>
<p><span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span></p>
<pre>{{.B.Pipeline.EmitLean}}</pre>
{{else}}
<p>vergo reports two separate checks so you can see exactly what succeeded.</p>
<p>In English: Accept(token, high) returns true if and only if token != 0 and token &gt;= high.</p>
<pre>{{.B.Proofs.AcceptContract}}</pre>
<div class="annot small">
<p><span class="mono">1</span> translation_validated — vergo re-checks that the generated Lean model agrees with the extracted Go IR on the checked interface. This checks the translation, not your property.</p>
<p><span class="mono">2</span> model_proved — Lean checked the proof of your contract against that model, and vergo's axiom audit confirmed the proof used no escape hatches or custom axioms (only standard logic: propext, Classical.choice, and Quot.sound).</p>
</div>
<p><span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span></p>
{{end}}
</div>
</div>
<div class="trust-box small">
<p><strong>Checked:</strong> The generated Lean model matches the extracted IR, and Lean verified the contract with no extra axioms.</p>
<p><strong>Still trusted:</strong> Go-to-IR extraction, Lean's kernel, and the compiled Go binary. Proofs cover Go source semantics, not machine code.</p>
</div>
<p>The pipeline translates whatever Go your agent wrote. Next, keep the contract locked and plant a bug in the Go code.</p>
</section>

<hr class="rule">

<section id="stop-3" class="stack">
<p class="eyebrow">Stop 3 · proofs</p>
<h2>Lock the spec, let the agent edit the Go</h2>
<p>With coding agents, the core discipline is separating what the code must do (the reviewed contract) from how it does it (the Go implementation). Here the contract stays fixed while you swap between the original Go and a planted bug.</p>
<p>Pick a function (Accept or Next) and switch between Original and Planted bug.</p>
<p class="row">
<a class="btn {{if eq .Fn "accept"}}{{else}}secondary{{end}}" href="/?fn=accept&amp;ver={{.Ver}}#stop-3">Accept</a>
<a class="btn {{if eq .Fn "next"}}{{else}}secondary{{end}}" href="/?fn=next&amp;ver={{.Ver}}#stop-3">Next</a>
<a class="btn {{if eq .Ver "orig"}}{{else}}secondary{{end}}" href="/?fn={{.Fn}}&amp;ver=orig#stop-3">Original</a>
<a class="btn {{if eq .Ver "bug"}}{{else}}secondary{{end}}" href="/?fn={{.Fn}}&amp;ver=bug#stop-3">Planted bug</a>
</p>
<div class="split">
<div>
{{if .Proof.Mutant}}<p class="note">Planted bug: {{if eq .Fn "accept"}}flipped comparison to token &lt;= high (accepts stale tokens){{else}}removed the MaxUint64 guard so Next wraps around to 0{{end}}</p>{{end}}
<pre>{{.Proof.Source}}</pre>
</div>
<div class="card stack">
{{if eq .Fn "accept"}}
<p>Contract in plain English: Accept(token, high) is true if and only if token != 0 and high &lt;= token.</p>
<pre>{{.B.Proofs.AcceptContract}}</pre>
{{else}}
<p>Contract in plain English: Next(epoch) returns epoch + 1 unless epoch is already MaxUint64, in which case it stays at MaxUint64 (never wraps to 0).</p>
<pre>{{.B.Proofs.NextContract}}</pre>
{{end}}
<p class="small">Checked on both 64-bit and 32-bit targets because Go's int width differs across architectures.</p>
{{range .Proof.Checks}}
<p>{{.Platform}}
{{if eq .Status "model_proved"}}<span class="status ok"><i class="ring"></i>model_proved</span>
{{else}}<span class="status bad"><i class="ring"></i>{{.Status}}</span>{{end}}
<span class="prov"><i class="mark mark-rec"></i>recorded at commit {{$.CommitShort}}</span></p>
{{end}}
{{if .Proof.Mutant}}
<p>Both go test, which includes a test for this case, and vergo reject the mutant. The difference: even if an agent deleted or forgot that unit test, the fixed contract still fails verification with proof_error.</p>
<pre>{{.Proof.GoTest.Stdout}}</pre>
{{else}}
<p>go test passes on a handful of examples. model_proved covers every uint64 input (all 2^128 pairs for Accept; all 2^64 epochs for Next).</p>
{{end}}
{{if eq .Fn "accept"}}
<details><summary>See Lean proof for Accept</summary>
<p class="small">The proof is 4 lines of Lean. You review the contract, not the proof script; Lean checks the proof.</p>
<pre>{{.B.Proofs.AcceptProof}}</pre>
</details>
{{end}}
</div>
</div>
<div class="trust-box small">
<p><strong>Checked:</strong> Accept and Next obey their contracts for every uint64 on linux/amd64 and linux/386, in the original recordings.</p>
<p><strong>Still trusted:</strong> That Protect actually calls Accept, persists r.High to storage, and handles delayed packets across nodes.</p>
</div>
<p>Both pure decisions are proved for every input. Does that mean the lease service is safe? No. A proof of one function says nothing about message order, expired leases, or crashes. For that, vergo tests your real Go service against a Quint model.</p>
</section>

<hr class="rule">

<section id="stop-4" class="stack">
<p class="eyebrow">Stop 4 · messages</p>
<h2>Test the order of events across nodes</h2>
<p>Distributed bugs happen between functions: a packet sits in the network while a lease expires, a second client takes over, and the stale write arrives late. A Quint model describes the allowed events and invariants as a short state machine. vergo replays sequences of those events against your real Go code and stops at the first step where code and model disagree.</p>
<p>The 12-step trace below: Client A acquires token 1 and sends a write that stalls in the network. Two clock ticks expire A's lease. Client B acquires token 2 and writes. Finally, A's delayed write arrives.</p>
<div class="split">
<div>
<p class="small">Real Go resource handler (Protect in lease.go) <span class="prov"><i class="mark mark-main"></i>on main</span></p>
<pre>{{(index .Excerpt "protect").Text}}</pre>
<p class="small">Quint model rule (fencing.qnt) <span class="prov"><i class="mark mark-main"></i>on main</span></p>
<pre>{{(index .Excerpt "accepts").Text}}</pre>
<p>Keep the Quint model (the spec) fixed. Swap the real Go resource between the original code and a buggy copy whose Accept always returns true.</p>
<p class="row">
<a class="btn {{if eq .Res "orig"}}{{else}}secondary{{end}}" href="/?res=orig&amp;step={{.Step}}#stop-4">Original Go resource</a>
<a class="btn {{if eq .Res "bug"}}{{else}}secondary{{end}}" href="/?res=bug&amp;step={{.Step}}#stop-4">Buggy Go (Accept always true)</a>
</p>
<p class="small muted">In both modes, the Quint model is the unchanged specification. vergo replays the same 12-step packet schedule against the real Go resource.</p>
</div>
<div>
<p class="row">
{{if gt .Step 0}}<a class="btn secondary" href="/?res={{.Res}}&amp;step={{sub .Step 1}}#stop-4">Previous</a>{{end}}
{{if lt .Step (sub (len .Trace.Steps) 1)}}<a class="btn secondary" href="/?res={{.Res}}&amp;step={{add .Step 1}}#stop-4">Next</a>{{end}}
<a class="btn secondary" href="/?res={{.Res}}&amp;step={{.B.Messages.FirstDiff}}#stop-4">Jump to step 12 (delayed write arrives)</a>
</p>
<div class="lanes">
{{range .Trace.Steps}}
<div class="event {{if eq .Index $.Step}}now{{end}} {{if and (eq $.Res "bug") (eq .Index $.B.Messages.FirstDiff)}}diff{{end}}">
<p class="small"><span class="mono">{{.Index}}</span> {{stepLabel .Index}}
{{if and (eq $.Res "bug") (eq .Index $.B.Messages.FirstDiff)}}<span class="status run"><i class="ring"></i>first difference</span>{{end}}
{{if and (eq $.Res "orig") (eq .Index 12)}}<span class="status ok"><i class="ring"></i>delayed write rejected</span>{{end}}</p>
{{if eq .Index $.Step}}<p class="small">fence {{.High}}, writes {{.Writes}}, rejections {{.Rejected}}, epoch {{.Epoch}}</p>{{end}}
</div>
{{end}}
</div>
<table>
<thead><tr><th></th><th>fence</th><th>writes</th><th>rejections</th></tr></thead>
<tbody>
<tr><td>Quint model (spec)</td>
<td class="num">{{(index .B.Messages.Original.Steps .Step).High}}</td>
<td class="num">{{(index .B.Messages.Original.Steps .Step).Writes}}</td>
<td class="num">{{(index .B.Messages.Original.Steps .Step).Rejected}}</td>
</tr>
<tr><td>{{if eq .Res "bug"}}Real Go replay (buggy Accept){{else}}Real Go replay{{end}}</td>
<td class="num">{{.Cur.High}}</td><td class="num">{{.Cur.Writes}}</td><td class="num">{{.Cur.Rejected}}</td></tr>
</tbody>
</table>
{{if eq .Res "bug"}}
<p class="small"><span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span> — vergo replay exited 1 at step 12: Go accepted A's stale write and rolled the fence back from 2 to 1.</p>
{{else}}
<p class="small"><span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span> — Go matched the model in all 12 steps.</p>
{{end}}
</div>
</div>
<details {{if .ShowRecovery}}open{{end}}><summary>Resource crash and restart</summary>
<p>The recorded eight-step recovery schedule crashes and restarts the resource after token 2 is written. <a href="/?recovery=1#stop-4">Show the 8-step recovery trace</a>.</p>
{{if .ShowRecovery}}
<p class="small"><span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span> — Go matched the model in all 8 steps. The delayed duplicate is rejected and the recorded fence stays 2.</p>
<ol class="small">{{range .B.Messages.Recovery.Steps}}<li><span class="mono">{{.Index}}</span> {{.Action}} {{.Pick}} fence {{.High}}</li>{{end}}</ol>
{{end}}
</details>
{{if eq .B.WAL.Choice "wal"}}
<details {{if .ShowWAL}}open{{end}}><summary>Second proof example — Write-ahead log header</summary>
<p>We also tried vergo on a binary WAL header encoder/decoder. All three rules (RuleHeaderRoundTrip, RuleHeaderCutOff, RuleHeaderFields) proved on linux/amd64 and linux/386. <a href="/?wal=1#stop-4">Show the WAL trial</a>.</p>
{{if .ShowWAL}}
<pre>{{(index .Excerpt "wal-header").Text}}</pre>
<p>RuleHeaderRoundTrip: amd64 {{index .B.WAL.Amd64 "RuleHeaderRoundTrip"}}, 386 {{index .B.WAL.I386 "RuleHeaderRoundTrip"}}.
<span class="status ok"><i class="ring"></i>proved</span>
<span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span></p>
{{end}}
</details>
{{end}}
<div class="trust-box small">
<p><strong>Checked:</strong> The original Go resource matched the Quint model on the recorded delayed-write replay and the recorded recovery replay.</p>
<p><strong>Still trusted:</strong> Model tests are not proofs. They only cover events in the model and schedules that ran. Quint uses unbounded math integers, while Stop 3's Lean proof covered the uint64 boundary.</p>
</div>
<p>That's vergo's production workflow today: Lean proves pure Go functions, and Quint tests event order against real Go. Both require external toolchains. Can vergo check a proof with a tiny Go program instead?</p>
<p class="small"><a href="https://github.com/nickethier/vergo/blob/{{.B.Commit}}/examples/models/deadline">deadline model</a> · <a href="https://github.com/nickethier/vergo/blob/{{.B.Commit}}/examples/distributed/fenced/README.md">fenced README</a></p>
</section>

<hr class="rule">

<section id="stop-5" class="stack">
<p class="eyebrow">Stop 5 · checker</p>
<h2>Shrinking what you trust (live in Go)</h2>
<p>Lean is a large external toolchain. When a proof is found, you don't want to trust a huge solver forever. You only need to trust a small verifier. Vergo's experimental native track writes a proof as a short list of steps, a certificate, that a small, auditable Go program checks.</p>
<p>Live demo: RuleInverse64 (Add64(x, y) - y == x). The native checker on main is an experimental v1 equality kernel; it does not emit certificates for Accept or Next yet, so Lean remains authoritative for production proofs.</p>
<div class="split">
<div>
<p>This checker is compiled into this page and runs live on every click. Check the valid certificate, damage a byte in step 0, or try six malformed certificates.</p>
<form method="post" action="/checker" class="row">
<button class="btn" name="action" value="check">Check certificate</button>
<button class="btn secondary" name="action" value="damage">Damage a step</button>
<button class="btn secondary" name="action" value="restore">Restore certificate</button>
</form>
{{if .Checked}}
<p>{{if .CheckOK}}<span class="status ok"><i class="ring"></i>accepted</span>{{else}}<span class="status bad"><i class="ring"></i>rejected</span>{{end}}
<span class="prov"><i class="mark mark-live"></i>checked live in this page</span></p>
<p class="mono small">{{.CheckMsg}}</p>
<p>{{.CheckExplain}}</p>
<p class="small">Checked live in this page by vergo's certificate checker, built from commit {{.CommitShort}}.</p>
<p class="note small">A checked certificate shows the steps match the obligation, not that the obligation matches the Go source.</p>
{{end}}
<p class="small">The native checker is experimental. Production Lean verification stays authoritative.</p>
<details><summary>Malformed cases</summary>
{{range .B.Checker.Malformed}}
<form method="post" action="/checker"><button class="btn secondary" name="action" value="malformed:{{.Name}}">{{.Name}}</button></form>
{{end}}
</details>
</div>
<div class="card">
<ol>{{range .B.Checker.Steps}}<li>{{.Words}}</li>{{end}}</ol>
<p><a href="/?cert={{.Cert}}&amp;bytes=1#stop-5">Show bytes</a></p>
{{if .ShowBytes}}<pre>{{if eq .Cert "damaged"}}{{.B.Checker.DamagedHex}}{{else}}{{.B.Checker.CertHex}}{{end}}</pre>
<p class="small">{{.B.Checker.DamageNote}}</p>{{end}}
</div>
</div>
<div class="trust-box small">
<p><strong>Checked live in this page:</strong> That the certificate's steps validly prove the recorded obligation bytes.</p>
<p><strong>Still trusted:</strong> That those obligation bytes were faithfully derived from Go source, and the Lean replay of the same certificate. Neither is re-run in this artifact.</p>
</div>
<h3>Native proofs track</h3>
<p class="small">Checked {{.B.NTrack.CheckedAt}}. No stage is marked live until its checker is vendored here; vergo prove is not shown until N7 merges.</p>
<ul class="list">
{{range .B.NTrack.Stages}}
<li class="card dash" style="display:block;margin:.5rem 0">
<p><strong>{{.Stage}}</strong> {{.Summary}}</p>
<p><span class="prov"><i class="mark mark-pr"></i>{{.State}}</span> <a href="{{.URL}}">#{{.Number}}</a></p>
</li>
{{end}}
</ul>
<p>You've seen rules and contracts, Quint models, and native certificates, and what each one leaves outside the claim. Here is the full verdict guide and how to try vergo on your own repo Monday.</p>
</section>

<hr class="rule">

<section id="stop-6" class="stack">
<p class="eyebrow">Stop 6 · try it</p>
<h2>What a verdict means and Monday quickstart</h2>
<p>The lease illustrates the table: model_proved for Accept and Next, and a model test for the delayed write.</p>
<table>
<thead><tr><th>Verdict</th><th>Meaning</th><th>Example from this tour</th></tr></thead>
<tbody>
<tr><td><span class="mono">proved</span></td><td>Lean checked a proof that the rule holds for every modeled input.</td><td>Fixed CanRefund, and the WAL header rules.</td></tr>
<tr><td><span class="mono">broken</span></td><td>vergo found a concrete input that breaks the rule.</td><td>Wrapping CanRefund: paid=1, refunded=1, amount=MaxUint64.</td></tr>
<tr><td><span class="mono">unproved</span></td><td>vergo found neither a proof nor a failing input.</td><td>None of the recorded tour runs ended unproved.</td></tr>
<tr><td><span class="mono">blocked</span></td><td>vergo cannot model the code the rule calls; vergo try can still test the rule.</td><td>None of the recorded tour runs were blocked.</td></tr>
</tbody>
</table>
<ul class="bullets">
<li><span class="mono">translation_validated</span> — the generated Lean model agrees with the extracted Go IR on the checked interface. It does not prove the contract.</li>
<li><span class="mono">model_proved</span> — Lean checked the contract against that model and the axiom audit passed. Accept and Next in Stop 3.</li>
</ul>
<p>A Quint model test runs your real Go code, including goroutines, against event sequences from the model. A pass covers the runs that were tried. It is not a proof, and it says nothing about events the model leaves out. The delayed write and the recovery replay in Stop 4 are that kind of test.</p>
<ul class="bullets">
<li>You still trust vergo's Go-to-Lean translation, your reviewed rule, contract, or model, any Assumes: lines in the report, Lean's pinned toolchain, and for models Quint plus the simulated clock and network.</li>
<li>Outside a rule proof: concurrency, databases, package initialization with side effects, reflection, unsafe, and the compiled binary.</li>
</ul>
<p><a href="https://github.com/nickethier/vergo/blob/{{.B.Commit}}/docs/guarantees.md">Full guarantees at the pinned commit</a></p>
<p>vergo works on ordinary Go, so a team doesn't adopt a new language to check what an agent wrote.</p>
<div class="try">
<div class="card"><h3>1. Start with Go only (2 min)</h3>
<pre>go install github.com/nickethier/vergo/cmd/vergo@latest
vergo scan
vergo try</pre>
<p class="small">Needs only Go 1.26+. vergo scan suggests starter rules; vergo try hunts for failing inputs without installing Lean.</p></div>
<div class="card"><h3>2. Add Lean and the agent skill</h3>
<pre>vergo setup
vergo verify ./...</pre>
<p class="small">vergo setup installs Lean 4.22.0 and writes a coding-agent skill into your module so your agent writes rules and never weakens them to pass.</p></div>
<div class="card"><h3>3. Add a Quint model for events</h3>
<pre>vergo setup -quint
vergo connect
vergo verify</pre>
<p class="small">Describe message order, timers, or crashes in Quint; vergo connect scaffolds the Go test that replays runs against your real code.</p></div>
</div>
<div class="card">
<h3>Prompt for your coding agent</h3>
<pre>Read the Vergo skill if it is in this module. Pick one function where a mistake would be expensive, such as a limit, a permission, a price or a state change. Write a RuleXxx function in a _test.go file that says what must be true. Run vergo try. If it finds a failing input, show me the input and say whether the code or the rule is wrong. Do not weaken the rule to make the check pass. If Lean is installed, run vergo verify ./... and report proved, broken, unproved or blocked for each rule.</pre>
</div>
<details>
<summary>On the roadmap: Modular contracts (12 open PRs)</summary>
<p>Modular contracts will check a function's guarantees and every reached direct caller without requiring each caller to author its own rule.</p>
<div class="try">
{{range .B.Contracts}}
<div class="card dash"><p><strong>{{.Stage}}</strong></p><p class="small">{{.Summary}}</p><p><span class="prov"><i class="mark mark-pr"></i>{{.State}}</span> <a href="{{.URL}}">#{{.Number}}</a></p></div>
{{end}}
</div>
</details>
<p class="small"><a href="https://nickethier.github.io/vergo/">website</a> ·
<a href="https://github.com/nickethier/vergo/blob/{{.B.Commit}}/docs/README.md">docs</a> ·
<a href="https://github.com/nickethier/vergo/blob/{{.B.Commit}}/docs/guarantees.md">guarantees</a> ·
<a href="https://github.com/nickethier/vergo/blob/{{.B.Commit}}/examples/README.md">examples</a> ·
<a href="https://github.com/nickethier/vergo/blob/{{.B.Commit}}/examples/distributed/fenced/README.md">fenced example</a> ·
<a href="https://github.com/nickethier/vergo/blob/{{.B.Commit}}/examples/models/deadline">deadline model</a></p>
<p class="mono small">Recordings and vendored checker files come from vergo commit {{.B.Commit}}.</p>
</section>
</main>
</body></html>`
