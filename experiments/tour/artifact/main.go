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
		"short": shortCommit,
		"add":   func(a, b int) int { return a + b },
		"sub":   func(a, b int) int { return a - b },
	}).Parse(pageHTML))

	mux := http.NewServeMux()
	mux.HandleFunc("GET /{$}", index)
	mux.HandleFunc("GET /style.css", func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "text/css; charset=utf-8")
		w.Write(css)
	})
	mux.HandleFunc("POST /checker", checker)
	mux.HandleFunc("GET /checker", func(w http.ResponseWriter, r *http.Request) {
		http.Redirect(w, r, "/?cert="+r.URL.Query().Get("cert")+"#stop-5", http.StatusSeeOther)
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
		Refund:       pick(q.Get("refund"), "fixed", "wrap"),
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

const pageHTML = `<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>A tour of vergo</title>
<link rel="stylesheet" href="/style.css">
</head><body>
<main class="page wide">
<p class="eyebrow">a tour of vergo</p>
<h1>Verify what your agent wrote, <span class="accent">in Go.</span></h1>
<p class="lede">vergo proves properties of one Go function with Lean, and tests a service against a Quint model of messages, failures and restarts.</p>
<p class="row"><a class="btn" href="#stop-1">Start the tour</a> <a class="btn secondary" href="#stop-6">Try it on your code</a></p>
<p class="legend small">
<span class="status"><i class="ring"></i>on main</span>
<span class="status"><i class="ring"></i>open PR</span>
<span class="status"><i class="ring"></i>recorded at commit {{.CommitShort}}</span>
<span class="status"><i class="ring"></i>checked live in this page</span>
</p>

<nav class="stops" aria-label="Stops">
<a href="#stop-1">Warm-up</a>
<a href="#stop-2">Pipeline</a>
<a href="#stop-3">Proofs</a>
<a href="#stop-4">Messages</a>
<a href="#stop-5">Checker</a>
<a href="#stop-6">Try it</a>
</nav>

<section id="stop-1" class="stack">
<p class="eyebrow">Stop 1 · warm-up</p>
<h2>A bug the tests miss</h2>
<p>The unit tests pass for both versions of the refund check. Only vergo finds the wrapping one.</p>
<div class="card split">
<div>
<p>Switch the return. The rule stays the same.</p>
<p class="row">
<a class="btn {{if eq .Refund "wrap"}}{{else}}secondary{{end}}" href="/?refund=wrap#stop-1">Wrapping return</a>
<a class="btn {{if eq .Refund "fixed"}}{{else}}secondary{{end}}" href="/?refund=fixed#stop-1">Fixed return</a>
</p>
<p class="small muted">About 1 minute. Next, one check and the order of messages.</p>
</div>
<div>
{{if eq .Refund "wrap"}}
<pre>return <span class="changed">refunded+amount &lt;= paid</span></pre>
<p><span class="status bad"><i class="ring"></i>broken</span> <span class="small">recorded at commit {{.CommitShort}}</span></p>
<pre>{{.B.Refund.WrapTry.Stdout}}</pre>
{{else}}
<pre>return <span class="changed">refunded &lt;= paid &amp;&amp; amount &lt;= paid-refunded</span></pre>
<p><span class="status ok"><i class="ring"></i>proved</span> <span class="small">recorded at commit {{.CommitShort}}</span></p>
<pre>{{.B.Refund.FixedVerify.Stdout}}</pre>
{{end}}
<details><summary>RuleCanRefund</summary><pre>{{.B.Refund.Rule}}</pre></details>
</div>
</div>
</section>

<hr class="rule">

<section id="stop-2" class="stack">
<p class="eyebrow">Stop 2 · pipeline</p>
<h2>What vergo does with Accept</h2>
<p>An issuer grants leases with increasing tokens. The resource rejects a write whose token is older than the newest one it accepted.</p>
<div class="diagram">
<div class="card"><p class="eyebrow">issuer</p><p>grants token 1, then 2</p></div>
<div class="card"><p class="eyebrow">client A</p><p>writes with token 1</p></div>
<div class="card"><p class="eyebrow">client B</p><p>writes with token 2</p></div>
<div class="card"><p class="eyebrow">resource</p><p>keeps the highest token</p></div>
</div>
<div class="split">
<ol class="stages">
<li><a href="/?stage=go#stop-2" {{if eq .Stage "go"}}aria-current="true"{{end}}><span class="mono">1</span> Go source</a></li>
<li><a href="/?stage=ssa#stop-2" {{if eq .Stage "ssa"}}aria-current="true"{{end}}><span class="mono">2</span> Extracted form</a></li>
<li><a href="/?stage=lean#stop-2" {{if eq .Stage "lean"}}aria-current="true"{{end}}><span class="mono">3</span> Lean model</a></li>
<li><a href="/?stage=result#stop-2" {{if eq .Stage "result"}}aria-current="true"{{end}}><span class="mono">4</span> Result</a></li>
</ol>
<div class="card">
{{if eq .Stage "go"}}
<p class="small muted">Excerpt of kernel.go and the call in Protect. <span class="status"><i class="ring"></i>on main</span></p>
<pre>{{(index .Excerpt "accept").Text}}
{{(index .Excerpt "next").Text}}
{{(index .Excerpt "protect-accept").Text}}</pre>
{{else if eq .Stage "ssa"}}
<p>vergo builds typed SSA and lowers it. This JSON is vergo’s intermediate form, recorded from <span class="mono">vergo extract</span>.</p>
<pre>{{.B.Pipeline.ExtractJSON}}</pre>
{{else if eq .Stage "lean"}}
<p>Excerpt of the Lean model from <span class="mono">vergo emit</span>. <span class="status"><i class="ring"></i>recorded at commit {{.CommitShort}}</span></p>
<pre>{{.B.Pipeline.EmitLean}}</pre>
{{else}}
<p>The contract says Accept is true exactly when the token is nonzero and at least the resource’s fence.</p>
<pre>{{.B.Proofs.AcceptContract}}</pre>
<div class="annot small">
<p><span class="mono">1</span> <span class="mono">translation_validated</span> means the generated Lean model agrees with the extracted program on the checked interface. It does not prove the contract.</p>
<p><span class="mono">2</span> <span class="mono">model_proved</span> means Lean checked the contract against that model, and the axiom audit accepted the proof.</p>
</div>
{{end}}
<details><summary>Glossary</summary>
<ul class="bullets">
<li><strong>SSA</strong> is the typed intermediate form vergo extracts from Go.</li>
<li><strong>Model</strong> here is the Lean program generated from that form, or a Quint model of messages.</li>
<li><strong>Axiom audit</strong> allows only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>.</li>
</ul>
</details>
</div>
</div>
</section>

<hr class="rule">

<section id="stop-3" class="stack">
<p class="eyebrow">Stop 3 · proofs</p>
<h2>Prove the two decisions</h2>
<p>The contract stays fixed. Only the Go function changes. Original results are recorded from <span class="mono">vergo verify fenced-next fenced-accept</span>.</p>
<p class="row">
<a class="btn {{if eq .Fn "accept"}}{{else}}secondary{{end}}" href="/?fn=accept&amp;ver={{.Ver}}#stop-3">Accept</a>
<a class="btn {{if eq .Fn "next"}}{{else}}secondary{{end}}" href="/?fn=next&amp;ver={{.Ver}}#stop-3">Next</a>
<a class="btn {{if eq .Ver "orig"}}{{else}}secondary{{end}}" href="/?fn={{.Fn}}&amp;ver=orig#stop-3">Original</a>
<a class="btn {{if eq .Ver "bug"}}{{else}}secondary{{end}}" href="/?fn={{.Fn}}&amp;ver=bug#stop-3">Planted bug</a>
</p>
<div class="split">
<div>
{{if .Proof.Mutant}}<p class="small">changed</p>{{end}}
<pre>{{.Proof.Source}}</pre>
</div>
<div class="card stack">
<p class="small muted">Fixed contract</p>
{{if eq .Fn "accept"}}<pre>{{.B.Proofs.AcceptContract}}</pre>{{else}}<pre>{{.B.Proofs.NextContract}}</pre>{{end}}
{{range .Proof.Checks}}
<p>{{.Platform}}
{{if eq .Status "model_proved"}}<span class="status ok"><i class="ring"></i>model_proved</span>
{{else}}<span class="status bad"><i class="ring"></i>{{.Status}}</span>{{end}}
<span class="small">recorded at commit {{$.CommitShort}}</span></p>
{{end}}
<details><summary>Accept proof</summary><pre>{{.B.Proofs.AcceptProof}}</pre></details>
</div>
</div>
<p class="small">The proofs cover the translated functions. Call sites and storage behavior are left to review and testing. Next matters because Issue refuses to grant a lease when Next returns the current epoch.</p>
</section>

<hr class="rule">

<section id="stop-4" class="stack">
<p class="eyebrow">Stop 4 · messages</p>
<h2>A delayed write across nodes</h2>
<p>A acquires token 1 and sends a write that is delayed. The lease expires. B acquires token 2 and writes. Then A’s delayed write arrives.</p>
<div class="split">
<div>
<pre>{{(index .Excerpt "protect").Text}}</pre>
<pre>{{(index .Excerpt "accepts").Text}}</pre>
<p class="row">
<a class="btn {{if eq .Res "orig"}}{{else}}secondary{{end}}" href="/?res=orig&amp;step={{.Step}}#stop-4">Original resource</a>
<a class="btn {{if eq .Res "bug"}}{{else}}secondary{{end}}" href="/?res=bug&amp;step={{.Step}}#stop-4">Resource accepts every write</a>
</p>
<p class="small muted">The model toggle changes the Quint model and does not run the Go resource. The Go view is a separate replay against the real code, including a temporary copy whose Accept returns true.</p>
</div>
<div>
<p class="row">
{{if gt .Step 0}}<a class="btn secondary" href="/?res={{.Res}}&amp;step={{sub .Step 1}}#stop-4">Previous</a>{{end}}
{{if lt .Step (sub (len .Trace.Steps) 1)}}<a class="btn secondary" href="/?res={{.Res}}&amp;step={{add .Step 1}}#stop-4">Next</a>{{end}}
<a class="btn secondary" href="/?res={{.Res}}&amp;step={{.B.Messages.FirstDiff}}#stop-4">Jump to the first difference</a>
</p>
<div class="lanes">
{{range .Trace.Steps}}
<div class="event {{if eq .Index $.Step}}now{{end}} {{if eq .Index $.B.Messages.FirstDiff}}diff{{end}}">
<p class="small"><span class="mono">{{.Index}}</span> {{.Action}} {{.Pick}}
{{if eq .Index $.B.Messages.FirstDiff}}<span class="status run"><i class="ring"></i>first difference</span>{{end}}</p>
{{if eq .Index $.Step}}<p class="small">fence {{.High}}, writes {{.Writes}}, rejections {{.Rejected}}, epoch {{.Epoch}}</p>{{end}}
</div>
{{end}}
</div>
<table>
<thead><tr><th></th><th>fence</th><th>writes</th><th>rejections</th></tr></thead>
<tbody>
<tr><td>model {{if eq .Res "bug"}}(buggy){{else}}original{{end}}</td>
{{if eq .Res "bug"}}
<td class="num">{{(index .B.Messages.BuggyModel.Steps .Step).High}}</td>
<td class="num">{{(index .B.Messages.BuggyModel.Steps .Step).Writes}}</td>
<td class="num">{{(index .B.Messages.BuggyModel.Steps .Step).Rejected}}</td>
{{else}}
<td class="num">{{(index .B.Messages.Original.Steps .Step).High}}</td>
<td class="num">{{(index .B.Messages.Original.Steps .Step).Writes}}</td>
<td class="num">{{(index .B.Messages.Original.Steps .Step).Rejected}}</td>
{{end}}
</tr>
<tr><td>Go {{if eq .Res "bug"}}replay, Accept always true{{else}}replay{{end}}</td>
<td class="num">{{.Cur.High}}</td><td class="num">{{.Cur.Writes}}</td><td class="num">{{.Cur.Rejected}}</td></tr>
</tbody>
</table>
<p class="small"><span class="status"><i class="ring"></i>recorded at commit {{.CommitShort}}</span>
{{if .Trace.ModelOnly}} model-only{{end}}
{{if eq .Res "orig"}} Go matched the model in all 12 steps.{{end}}
</p>
</div>
</div>
<details {{if .ShowRecovery}}open{{end}}><summary>Resource restart</summary>
<p><a href="/?recovery=1#stop-4">Show the eight-step recovery case</a>. Losing the sync for token 2 restores fence 1 after restart.</p>
{{if .ShowRecovery}}
<p class="small">recorded at commit {{.CommitShort}}. Go matched the model in all 8 steps.</p>
<ol class="small">{{range .B.Messages.Recovery.Steps}}<li><span class="mono">{{.Index}}</span> {{.Action}} fence {{.High}}</li>{{end}}</ol>
{{end}}
</details>
{{if eq .B.WAL.Choice "wal"}}
<details {{if .ShowWAL}}open{{end}}><summary>Write-ahead log header</summary>
<p>The header round trip proved on linux/amd64 and linux/386. <a href="/?wal=1#stop-4">Show the trial</a>.</p>
{{if .ShowWAL}}
<pre>{{(index .Excerpt "wal-header").Text}}</pre>
<p>RuleHeaderRoundTrip: amd64 {{index .B.WAL.Amd64 "RuleHeaderRoundTrip"}}, 386 {{index .B.WAL.I386 "RuleHeaderRoundTrip"}}.
<span class="status ok"><i class="ring"></i>proved</span>
<span class="small">recorded at commit {{.CommitShort}}</span></p>
{{end}}
</details>
{{end}}
<p>The fenced-conformance target compares the real Go code with the model, and a pass covers the runs that were tried. It is not a proof. The Quint model uses mathematical integers, while the Lean proof covers the uint64 boundary.</p>
<p class="small"><a href="https://github.com/nickethier/vergo/blob/{{.B.Commit}}/examples/models/deadline">deadline model</a> · <a href="https://github.com/nickethier/vergo/blob/{{.B.Commit}}/examples/distributed/fenced/README.md">fenced README</a></p>
</section>

<hr class="rule">

<section id="stop-5" class="stack">
<p class="eyebrow">Stop 5 · checker</p>
<h2>A proof checked by a small Go program</h2>
<p>vergo can write a proof as a list of small steps, and a small program written in Go checks each step. The live recheck uses the checker on main.</p>
<div class="split">
<div>
<p>{{.B.Checker.Example}}</p>
<form method="post" action="/checker" class="row">
<button class="btn" name="action" value="check">Check certificate</button>
<button class="btn secondary" name="action" value="damage">Damage a step</button>
<button class="btn secondary" name="action" value="restore">Restore certificate</button>
</form>
{{if .Checked}}
<p>{{if .CheckOK}}<span class="status ok"><i class="ring"></i>accepted</span>{{else}}<span class="status bad"><i class="ring"></i>rejected</span>{{end}}
<span class="small">checked live in this page</span></p>
<p class="mono small">{{.CheckMsg}}</p>
<p class="small">Checked live in this page by vergo’s certificate checker, built from commit {{.CommitShort}}.</p>
<p class="note small">A checked certificate shows the steps match the obligation, not that the obligation matches the Go source. That the obligation matches the Go source, and the Lean replay of the same certificate, are recorded from real runs, not redone here.</p>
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
<h3>Native proofs track</h3>
<p class="small">Checked {{.B.NTrack.CheckedAt}}. A merged stage is not run live in this page until its checker is vendored. Until N7 merges, this tour does not show <span class="mono">vergo prove</span> as a command.</p>
<ul class="list">
{{range .B.NTrack.Stages}}
<li class="card dash" style="display:block;margin:.5rem 0">
<p><strong>{{.Stage}}</strong> {{.Summary}}</p>
<p><span class="status"><i class="ring"></i>{{.State}}</span> <a href="{{.URL}}">#{{.Number}}</a></p>
</li>
{{end}}
</ul>
</section>

<hr class="rule">

<section id="stop-6" class="stack">
<p class="eyebrow">Stop 6 · try it</p>
<h2>What a result means</h2>
<p>The lease illustrates the table: <span class="mono">model_proved</span> for Accept and Next, and a model test for the delayed write.</p>
<pre>{{.B.Guarantees}}</pre>
<ul class="bullets">
<li>One issuer, authentic tokens, atomic successful sync, no torn writes.</li>
<li>Concurrency, databases, the compiled binary, and library calls assumed to match Go’s documentation stay outside a proof.</li>
</ul>
<p>vergo works on ordinary Go, so a team doesn’t adopt a new language to check what an agent wrote.</p>
<h3>Modular contracts</h3>
<div class="try">
{{range .B.Contracts}}
<div class="card dash"><p><strong>{{.Stage}}</strong></p><p class="small">{{.Summary}}</p><p><span class="status"><i class="ring"></i>{{.State}}</span> <a href="{{.URL}}">#{{.Number}}</a></p></div>
{{end}}
</div>
<div class="try">
<div class="card"><h3>Run the proofs</h3><pre>git clone https://github.com/nickethier/vergo
cd vergo
go build -o ./vergo ./cmd/vergo
./vergo verify fenced-next fenced-accept</pre></div>
<div class="card"><h3>Add the model</h3><pre>vergo setup -quint
./vergo verify fenced-protocol fenced-conformance</pre></div>
<div class="card"><h3>Try your own code</h3><p class="small">Pick one function where a mistake would be expensive. Write a RuleXxx function. Run vergo try. Do not weaken the rule to make the check pass.</p></div>
</div>
<p class="small"><a href="https://nickethier.github.io/vergo/">website</a> ·
<a href="https://github.com/nickethier/vergo/blob/{{.B.Commit}}/docs/README.md">docs</a> ·
<a href="https://github.com/nickethier/vergo/blob/{{.B.Commit}}/examples/README.md">examples</a> ·
<a href="https://github.com/nickethier/vergo/blob/{{.B.Commit}}/examples/models/deadline">deadline model</a></p>
<p class="mono small">Recordings and vendored checker files come from vergo commit {{.B.Commit}}.</p>
</section>
</main>
</body></html>`
