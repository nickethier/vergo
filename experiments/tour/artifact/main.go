// Vergo tour: one scrolling page. Recorded results come from data/bundle.json.
// The certificate checker in this process is the live part.
package main

import (
	"context"
	_ "embed"
	"encoding/hex"
	"encoding/json"
	"fmt"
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

//go:embed data/lost-sync.itf.json
var recoveryITF []byte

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
		Runs   []run             `json:"runs"`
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
	FnSource     string
	IR           string
	Obligation   string
	CertBytes    string
	Trace        traceView
	Cur          step
	CommitShort  string
	RowsMatch    bool
	WALRules     []walRule
	Recovery     []recoveryRow
}

type walRule struct {
	Name        string
	Amd64       string
	I386        string
	Assumptions []string
}

type recoveryRow struct {
	Index     int
	Label     string
	High      int
	Decisions string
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
	d.FnSource = selectedFunc(d.Proof.Source, d.Proof.Func)
	d.IR = readableJSON(tour.Pipeline.ExtractJSON)
	d.Obligation = obligationTree(d.Cert)
	d.CertBytes = certBytes(d.Cert)
	if d.Res == "bug" {
		d.Trace = tour.Messages.BuggyGo
	} else {
		d.Trace = tour.Messages.Original
	}
	maxStep := 0
	if n := len(d.Trace.Steps); n > 0 {
		maxStep = n - 1
	}
	if q.Get("step") == "" {
		d.Step = clampStep(tour.Messages.FirstDiff, maxStep)
	} else {
		d.Step = clampStep(atoi(q.Get("step")), maxStep)
	}
	if d.Step < len(d.Trace.Steps) {
		d.Cur = d.Trace.Steps[d.Step]
	}
	if d.Step < len(tour.Messages.Original.Steps) {
		spec := tour.Messages.Original.Steps[d.Step]
		d.RowsMatch = spec.High == d.Cur.High && spec.Writes == d.Cur.Writes && spec.Rejected == d.Cur.Rejected
	}
	d.WALRules = walRules(tour)
	d.Recovery = recoveryRows()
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

func readableJSON(s string) string {
	s = strings.ReplaceAll(s, `\u003c`, "<")
	s = strings.ReplaceAll(s, `\u003e`, ">")
	s = strings.ReplaceAll(s, `\u0026`, "&")
	return s
}

func selectedFunc(src, name string) string {
	marker := "func " + name + "("
	i := strings.Index(src, marker)
	if i < 0 {
		return src
	}
	start := i
	for start > 0 {
		prev := strings.LastIndex(src[:start-1], "\n")
		line := strings.TrimSpace(src[prev+1 : start-1])
		if !strings.HasPrefix(line, "//") {
			break
		}
		start = prev + 1
	}
	depth := 0
	seen := false
	for j := i; j < len(src); j++ {
		switch src[j] {
		case '{':
			depth++
			seen = true
		case '}':
			depth--
			if seen && depth == 0 {
				return strings.TrimSpace(src[start : j+1])
			}
		}
	}
	return strings.TrimSpace(src[start:])
}

func certBytes(cert string) string {
	switch cert {
	case "damaged":
		return tour.Checker.DamagedHex
	case "", "valid", "check", "restore":
		return tour.Checker.CertHex
	}
	name := strings.TrimPrefix(cert, "malformed:")
	for _, m := range tour.Checker.Malformed {
		if m.Name == name {
			return m.Hex
		}
	}
	return tour.Checker.CertHex
}

func obligationTree(cert string) string {
	obHex := tour.Checker.ObligationHex
	if strings.HasPrefix(cert, "malformed:") {
		name := strings.TrimPrefix(cert, "malformed:")
		for _, m := range tour.Checker.Malformed {
			if m.Name == name {
				obHex = m.ObligationHex
				break
			}
		}
	}
	wire, err := hex.DecodeString(obHex)
	if err != nil {
		return ""
	}
	ob, err := logic.Decode(wire)
	if err != nil {
		return ""
	}
	spec := ob.Spec()
	var b strings.Builder
	for i, n := range spec.Nodes {
		fmtNode(&b, i, n)
	}
	if len(spec.Assumptions) == 0 {
		b.WriteString("assumptions: none\n")
	} else {
		fmt.Fprintf(&b, "assumptions: %v\n", spec.Assumptions)
	}
	fmt.Fprintf(&b, "conclusion: node %d\n", spec.Conclusion)
	return b.String()
}

func fmtNode(b *strings.Builder, i int, n logic.Node) {
	switch n.Op {
	case logic.Arg:
		name := fmt.Sprintf("input %d", n.Value)
		if n.Value == 0 {
			name = "x"
		} else if n.Value == 1 {
			name = "y"
		}
		fmt.Fprintf(b, "node %d: %s\n", i, name)
	case logic.Const:
		fmt.Fprintf(b, "node %d: %d\n", i, n.Value)
	case logic.Add:
		if len(n.Args) == 2 {
			fmt.Fprintf(b, "node %d: node %d + node %d\n", i, n.Args[0], n.Args[1])
			return
		}
		fmt.Fprintf(b, "node %d\n", i)
	case logic.Sub:
		if len(n.Args) == 2 {
			fmt.Fprintf(b, "node %d: node %d - node %d\n", i, n.Args[0], n.Args[1])
			return
		}
		fmt.Fprintf(b, "node %d\n", i)
	case logic.Lt:
		if len(n.Args) == 2 {
			fmt.Fprintf(b, "node %d: node %d < node %d\n", i, n.Args[0], n.Args[1])
			return
		}
		fmt.Fprintf(b, "node %d\n", i)
	case logic.Le:
		if len(n.Args) == 2 {
			fmt.Fprintf(b, "node %d: node %d <= node %d\n", i, n.Args[0], n.Args[1])
			return
		}
		fmt.Fprintf(b, "node %d\n", i)
	case logic.Eq:
		if len(n.Args) == 2 {
			fmt.Fprintf(b, "node %d: node %d equals node %d\n", i, n.Args[0], n.Args[1])
			return
		}
		fmt.Fprintf(b, "node %d\n", i)
	case logic.Not:
		if len(n.Args) == 1 {
			fmt.Fprintf(b, "node %d: not node %d\n", i, n.Args[0])
			return
		}
		fmt.Fprintf(b, "node %d\n", i)
	default:
		fmt.Fprintf(b, "node %d\n", i)
	}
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

func walRules(b bundle) []walRule {
	amd := map[string][]string{}
	for _, run := range b.WAL.Runs {
		if run.Platform != "linux/amd64" {
			continue
		}
		var parsed struct {
			Result struct {
				Rules []struct {
					Name, Status string
					Assumptions  []string
				} `json:"rules"`
			} `json:"result"`
		}
		if json.Unmarshal([]byte(run.Stdout), &parsed) != nil {
			continue
		}
		for _, rule := range parsed.Result.Rules {
			amd[rule.Name] = rule.Assumptions
		}
	}
	names := []string{"RuleHeaderRoundTrip", "RuleHeaderCutOff", "RuleHeaderFields"}
	var out []walRule
	for _, name := range names {
		out = append(out, walRule{
			Name: name, Amd64: b.WAL.Amd64[name], I386: b.WAL.I386[name], Assumptions: amd[name],
		})
	}
	return out
}

func recoveryRows() []recoveryRow {
	var trace struct {
		States []map[string]any `json:"states"`
	}
	if json.Unmarshal(recoveryITF, &trace) != nil {
		return nil
	}
	labels := []string{
		"resource starts with fence 0",
		"A sends a write with token 1",
		"that write is duplicated",
		"the first copy arrives and the fence becomes 1",
		"B sends a write with token 2",
		"B's write arrives and the fence becomes 2",
		"the resource crashes",
		"the resource restarts and keeps fence 2",
		"A's delayed duplicate arrives and is rejected; fence stays 2",
	}
	var out []recoveryRow
	for i, st := range trace.States {
		label := "step"
		if i < len(labels) {
			label = labels[i]
		}
		high := 0
		if m, ok := st["high"].(map[string]any); ok {
			if s, ok := m["#bigint"].(string); ok {
				high = atoi(s)
			}
		}
		dec := "none yet"
		if raw, ok := st["decisions"].([]any); ok && len(raw) > 0 {
			parts := make([]string, len(raw))
			for j, v := range raw {
				if v == true {
					parts[j] = "accepted"
				} else {
					parts[j] = "rejected"
				}
			}
			dec = strings.Join(parts, ", ")
		}
		out = append(out, recoveryRow{Index: i, Label: label, High: high, Decisions: dec})
	}
	return out
}

func checkExplain(which string, ok bool) string {
	switch which {
	case "valid", "check", "restore":
		if ok {
			return "Both steps matched the statement to be proved: step 0 used cancel, which undoes a matching add and subtract, and step 1 concluded that the equality holds."
		}
	case "damaged":
		return "Step 0 was altered, so the cancel step no longer matches the recorded subtract, and the checker rejected the proof. The raw message names that cancel rule as rule 6."
	case "malformed:outside scope":
		return "Step 0 tried to use an assumption that this statement does not have. The raw message names that assume rule as rule 1."
	case "malformed:wrong hypothesis":
		return "Every step was locally valid, but the last step did not prove the required conclusion."
	case "malformed:node as hypothesis":
		return "Step 0 pointed at an expression where the assume rule needs an assumption number. The raw message names that assume rule as rule 1."
	case "malformed:holds as equality":
		return "Step 1 tried to reverse a yes-or-no fact as if it were an equality. The raw message names that reverse rule as rule 3."
	case "malformed:refl out of range":
		return "Step 0 asked whether an expression equals itself, but the expression number is outside the statement. The raw message names that reflexivity rule as rule 2."
	case "malformed:equality as holds":
		return "The final step derived an equality, but the conclusion needed a yes-or-no fact."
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
<p>The tour shows two kinds of check: proofs that one Go function is correct for every input, and tests that the order of events across machines matches a short model. You write no Lean.</p>
<p class="row"><a class="btn" href="#stop-1">Start the tour</a> <a class="btn secondary" href="#stop-6">Try it on your code</a></p>
<p class="legend small">
<span class="prov"><i class="mark mark-main"></i>on main</span>
<span class="prov"><i class="mark mark-pr"></i>open PR</span>
<span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span>
<span class="prov"><i class="mark mark-live"></i>checked live in this page</span>
</p>
<p class="small muted">The lease is the running example. First, a 60-second warm-up shows a bug that go test misses.</p>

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
<p>Before the lease service, take 60 seconds on one Go function. Both versions of CanRefund below pass go test. Unit tests only check inputs someone thought to write down.</p>
<p>A Go rule is an ordinary function named RuleXxx in a _test.go file that returns true whenever the property you want to always hold is true. It imports nothing from vergo and does not touch go.mod. vergo try searches for an input that makes the rule return false. vergo verify tries to prove that no such input exists. try does not prove anything.</p>
<div class="card split">
<div>
<p>Toggle the return. The rule and the unit tests stay unchanged.</p>
<p class="row">
<a class="btn {{if eq .Refund "wrap"}}{{else}}secondary{{end}}" href="/?refund=wrap#stop-1">Wrapping return (buggy)</a>
<a class="btn {{if eq .Refund "fixed"}}{{else}}secondary{{end}}" href="/?refund=fixed#stop-1">Fixed return</a>
</p>
{{if eq .Refund "wrap"}}
<p>This selection is the wrapping return. go test passed. vergo try found a breaking input.</p>
<p>go test: <span class="status ok"><i class="ring"></i>passed</span> <span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span></p>
<pre>{{.B.Refund.WrapTests.Stdout}}</pre>
<p>vergo try: <span class="status bad"><i class="ring"></i>broken</span> <span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span></p>
<pre>{{.B.Refund.WrapTry.Stdout}}</pre>
<p>refunded + amount overflows uint64 and wraps to 0, so CanRefund approves a massive refund. The unit tests never tried amount = MaxUint64.</p>
{{else}}
<p>This selection is the fixed return. go test still passed. vergo verify proved the rule.</p>
<p>go test: <span class="status ok"><i class="ring"></i>passed</span> <span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span></p>
<pre>{{.B.Refund.FixedTests.Stdout}}</pre>
<p>vergo verify: <span class="status ok"><i class="ring"></i>proved</span> <span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span></p>
<pre>{{.B.Refund.FixedVerify.Stdout}}</pre>
<p>Comparing without adding removes the wraparound. The recorded verify proved RuleCanRefund on linux/amd64.</p>
{{end}}
</div>
<div>
{{if eq .Refund "wrap"}}
<pre>{{.B.Refund.WrapSource}}</pre>
{{else}}
<pre>{{.B.Refund.FixedSource}}</pre>
{{end}}
<details><summary>See RuleCanRefund and TestCanRefund</summary>
<p class="small">The if refunded &gt; paid { return true } guard skips impossible starting states, so the rule only checks valid payments.</p>
<pre>{{.B.Refund.Rule}}</pre>
</details>
</div>
</div>
<div class="trust-box small">
{{if eq .Refund "wrap"}}
<p><strong>Checked:</strong> vergo try found paid=1, refunded=1, amount=18446744073709551615. That input breaks RuleCanRefund. go test still passed. This is a counterexample, not a proof.</p>
<p><strong>Still trusted:</strong> That RuleCanRefund says what you meant, and that callers do not violate refunded &lt;= paid.</p>
{{else}}
<p><strong>Checked:</strong> The recorded linux/amd64 verify proved RuleCanRefund for the modeled uint64 inputs.</p>
<p><strong>Still trusted:</strong> That RuleCanRefund says what you meant, and that callers do not violate refunded &lt;= paid.</p>
{{end}}
</div>
{{if eq .Refund "wrap"}}
<p>You wrote zero Lean, the proof checker, and vergo found an input your tests missed. Could it also prove that no such input exists? To see how, follow one function from the lease service through vergo's pipeline.</p>
{{else}}
<p>The fixed function is proved. Lean is the proof checker; you do not write Lean yourself. Next, follow one function from the lease service through the same pipeline, so you can see how ordinary Go becomes that proof.</p>
{{end}}
</section>

<hr class="rule">

<section id="stop-2" class="stack">
<p class="eyebrow">Stop 2 · pipeline</p>
<h2>How Go becomes a proof</h2>
<p>The running example is a distributed lease service (examples/distributed/fenced). An issuer hands out strictly increasing fencing tokens. The token is the lease epoch: the number of the current lease. A storage resource remembers the highest token it has seen and rejects older writes. Your agent wrote Accept and Next in ordinary Go.</p>
<div class="diagram">
<div class="card"><p class="eyebrow">issuer</p><p>hands out token 1, then 2</p></div>
<div class="card"><p class="eyebrow">client A</p><p>holds token 1, write gets delayed</p></div>
<div class="card"><p class="eyebrow">client B</p><p>gets token 2 after A's lease expires</p></div>
<div class="card"><p class="eyebrow">resource</p><p>keeps highest token, rejects older writes</p></div>
</div>
<p>A contract is the reviewed statement the Go function must satisfy. Step through the four stages vergo runs on kernel.Accept.</p>
<div class="split">
<ol class="stages">
<li><a href="/?stage=go#stop-2" {{if eq .Stage "go"}}aria-current="true"{{end}}><span class="mono">1</span> Go source</a></li>
<li><a href="/?stage=ssa#stop-2" {{if eq .Stage "ssa"}}aria-current="true"{{end}}><span class="mono">2</span> Extracted form</a></li>
<li><a href="/?stage=lean#stop-2" {{if eq .Stage "lean"}}aria-current="true"{{end}}><span class="mono">3</span> Lean model</a></li>
<li><a href="/?stage=result#stop-2" {{if eq .Stage "result"}}aria-current="true"{{end}}><span class="mono">4</span> Result</a></li>
</ol>
<div class="card">
<p class="small">Selected stage: {{if eq .Stage "go"}}Go source{{else if eq .Stage "ssa"}}extracted form{{else if eq .Stage "lean"}}Lean model{{else}}result{{end}}. The panel below is the recorded output for that stage.</p>
{{if eq .Stage "go"}}
<p>You write and review ordinary Go. Accept is true when the token is nonzero and at least the resource's highest accepted token. Next advances the epoch and stays at MaxUint64 instead of wrapping to 0. Protect calls Accept before it updates the fence.</p>
<p><span class="prov"><i class="mark mark-main"></i>on main</span></p>
<pre>{{(index .Excerpt "accept").Text}}
{{(index .Excerpt "next").Text}}</pre>
<p class="small">Protect calls <span class="mono">kernel.Accept(token, r.High)</span>.</p>
{{else if eq .Stage "ssa"}}
<p>vergo uses Go's type checker and builds SSA, the simplified control-flow form the Go compiler uses. It then lowers that to IR, vergo's JSON version of the function, so types, branches, and integer widths are explicit.</p>
<p>Look for the entry branch on token &gt; 0, and the comparison token &gt;= high.</p>
<p><span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span></p>
<details><summary>Show the recorded JSON IR</summary><pre>{{.IR}}</pre></details>
{{else if eq .Stage "lean"}}
<p>From that IR, vergo emits a Lean program. Lean is a proof assistant, the checker for these proofs. You do not write this file. Open the model only if you want the generated text. Skip the earlier definitions: they are the shared interpreter vergo uses for every function. The Accept lines are the ones that mention token and high.</p>
<p><span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span></p>
<details><summary>Show the recorded Lean model</summary><pre>{{.B.Pipeline.EmitLean}}</pre></details>
{{else}}
<p>vergo reports two separate checks.</p>
<p>In English: Accept(token, high) returns true if and only if token != 0 and token &gt;= high.</p>
<p class="small">The Lean below says the same thing. <span class="mono">implementation</span> is Accept translated to Lean. <span class="mono">∀ token high : Nat</span> means for every token and high. <span class="mono">Nat</span> means a natural number. <span class="mono">Prop</span> means a statement that is true or false. <span class="mono">↔</span> means if and only if.</p>
<details><summary>Show the Lean contract</summary><pre>{{.B.Proofs.AcceptContract}}</pre></details>
<div class="annot small">
<p><span class="mono">1</span> translation_validated — the generated Lean model agrees with the extracted IR on the checked interface. This checks the translation, not the contract.</p>
<p><span class="mono">2</span> model_proved — Lean accepted the proof and the axiom audit passed. The axiom audit checks which starting facts the proof used. The allowed ones are propext, Classical.choice, and Quot.sound: three standard axioms of Lean's logic. A proof that used anything else would not count.</p>
</div>
<p><span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span></p>
{{end}}
</div>
</div>
<div class="trust-box small">
{{if eq .Stage "result"}}
<p><strong>Checked:</strong> The generated Lean model matches the extracted IR, and Lean verified the contract. model_proved means Lean accepted the proof and the axiom audit passed.</p>
{{else}}
<p><strong>Checked:</strong> This stage shows the recorded source or output for Accept. The two proof claims are on the Result stage.</p>
{{end}}
<p><strong>Still trusted:</strong> Go-to-IR extraction, and Lean's kernel (the small checker inside Lean that accepts or rejects a finished proof).</p>
<p>The compiled binary is outside the claim: proofs cover Go source semantics, not machine code.</p>
</div>
<p>The pipeline translates the Go your agent wrote. A later edit can still break the contract. Next, keep the contract fixed and plant a bug in the Go.</p>
</section>

<hr class="rule">

<section id="stop-3" class="stack">
<p class="eyebrow">Stop 3 · proofs</p>
<h2>Lock the spec, let the agent edit the Go</h2>
<p>What this stop shows is the fixed contract. The reviewed statement stays the same while the Go changes, and vergo checks it for every input, not only the inputs a test names. Here the tests happen to catch both planted bugs. Stop 1 is the case where the tests passed and vergo found the input they missed.</p>
<p>Pick Accept or Next, then Original or Planted bug.</p>
<p class="row">
<a class="btn {{if eq .Fn "accept"}}{{else}}secondary{{end}}" href="/?fn=accept&amp;ver={{.Ver}}#stop-3">Accept</a>
<a class="btn {{if eq .Fn "next"}}{{else}}secondary{{end}}" href="/?fn=next&amp;ver={{.Ver}}#stop-3">Next</a>
<a class="btn {{if eq .Ver "orig"}}{{else}}secondary{{end}}" href="/?fn={{.Fn}}&amp;ver=orig#stop-3">Original</a>
<a class="btn {{if eq .Ver "bug"}}{{else}}secondary{{end}}" href="/?fn={{.Fn}}&amp;ver=bug#stop-3">Planted bug</a>
</p>
{{if .Proof.Mutant}}
<p>Showing the planted {{.Proof.Func}} bug. The contract is unchanged. The recorded status is proof_error, and the recorded go test run also failed.</p>
{{else}}
<p>Showing the original {{.Proof.Func}}. The recorded status is model_proved on both platforms.</p>
{{end}}
<div class="split">
<div>
{{if .Proof.Mutant}}<p class="note">Planted bug: {{if eq .Fn "accept"}}the comparison became token &lt;= high, so a stale token can be accepted{{else}}the MaxUint64 guard now returns epoch + 1, so Next wraps to 0{{end}}</p>{{end}}
<pre>{{.FnSource}}</pre>
</div>
<div class="card stack">
{{if eq .Fn "accept"}}
<p>Contract in plain English: Accept(token, high) is true if and only if token != 0 and high &lt;= token.</p>
<p class="small">The Lean below says the same thing. <span class="mono">implementation</span> is Accept translated to Lean. <span class="mono">∀ token high : Nat</span> means for every token and high. <span class="mono">Nat</span> means a natural number. <span class="mono">Prop</span> means a statement that is true or false. <span class="mono">↔</span> means if and only if.</p>
<details><summary>Show the Lean contract</summary><pre>{{.B.Proofs.AcceptContract}}</pre></details>
{{else}}
<p>Contract in plain English: Next(epoch) returns epoch + 1 unless epoch is already MaxUint64, in which case it stays at MaxUint64 and never wraps to 0.</p>
<p class="small">The Lean below says the same thing. <span class="mono">implementation</span> is Next translated to Lean. <span class="mono">∀ epoch : Nat</span> means for every epoch. <span class="mono">Nat</span> means a natural number. <span class="mono">Prop</span> means a statement that is true or false.</p>
<details><summary>Show the Lean contract</summary><pre>{{.B.Proofs.NextContract}}</pre></details>
{{end}}
<p class="small">The recorded checks ran on linux/amd64 and linux/386. The functions use uint64 and bool. Each platform was checked separately.</p>
{{range .Proof.Checks}}
<p>{{.Platform}}
{{if eq .Status "model_proved"}}<span class="status ok"><i class="ring"></i>model_proved</span>
{{else}}<span class="status bad"><i class="ring"></i>{{.Status}}</span>{{end}}
<span class="prov"><i class="mark mark-rec"></i>recorded at commit {{$.CommitShort}}</span></p>
{{end}}
<p class="small"><span class="mono">model_proved</span>: Lean checked a proof that the contract holds for every input. <span class="mono">proof_error</span>: Lean could not complete the proof of the unchanged contract, so the check fails. That status is not a counterexample by itself.</p>
{{if .Proof.Mutant}}
<p>Here the existing tests also fail. The recorded go test output is below. The contract still has to hold for every input, including inputs those tests never tried.</p>
<pre>{{.Proof.GoTest.Stdout}}</pre>
{{else}}
<p>go test checks a handful of examples. model_proved covers every uint64 input: all 2^128 pairs for Accept, and all 2^64 epochs for Next.</p>
{{end}}
{{if and (eq .Fn "accept") (not .Proof.Mutant)}}
<details><summary>See Lean proof for Accept</summary>
<p class="small">You review the contract. Lean checks the proof. This is the recorded proof for the original Accept.</p>
<pre>{{.B.Proofs.AcceptProof}}</pre>
</details>
{{end}}
{{if and (eq .Fn "accept") .Proof.Mutant}}
<p class="small">The planted Accept bug has no proof on this page. Lean returned proof_error. The original Accept proof is shown only when Original is selected.</p>
{{end}}
</div>
</div>
<div class="trust-box small">
<p><strong>Checked:</strong> The original Accept and Next recordings are model_proved on linux/amd64 and linux/386. The planted bugs are proof_error on both platforms.</p>
<p><strong>Still trusted:</strong> That Protect calls Accept, stores r.High, and sees delayed packets across nodes.</p>
</div>
<p>Both pure decisions are proved for every input. That does not make the lease service safe. A proof of one function says nothing about message order, expired leases, or crashes. For that, vergo tests the real Go service against a Quint model, a short description of which events may happen in which order.</p>
</section>

<hr class="rule">

<section id="stop-4" class="stack">
<p class="eyebrow">Stop 4 · messages</p>
<h2>Test the order of events across nodes</h2>
<p>Distributed bugs happen between functions: a packet sits in the network while a lease expires, a second client takes over, and the stale write arrives late. A Quint model is a short state machine of allowed events. vergo replays those events against the real Go code and stops at the first step where code and model disagree.</p>
<p>Start at step 12 to see the delayed write arrive. Client A acquires token 1 and sends a write that stalls. Two clock ticks expire A's lease. Client B acquires token 2 and writes. Then A's delayed write arrives.</p>
<div class="split">
<div>
<p class="small">Real Go resource handler (Protect in lease.go) <span class="prov"><i class="mark mark-main"></i>on main</span></p>
<pre>{{(index .Excerpt "protect").Text}}</pre>
<p class="small">Quint model rule (fencing.qnt) <span class="prov"><i class="mark mark-main"></i>on main</span></p>
<pre>{{(index .Excerpt "accepts").Text}}</pre>
<p>Keep the Quint model fixed. Swap the real Go resource between the original code and a buggy copy.</p>
<p class="row">
<a class="btn {{if eq .Res "orig"}}{{else}}secondary{{end}}" href="/?res=orig&amp;step={{.Step}}#stop-4">Original Go resource</a>
<a class="btn {{if eq .Res "bug"}}{{else}}secondary{{end}}" href="/?res=bug&amp;step={{.Step}}#stop-4">Buggy Go (Accept always true)</a>
</p>
{{if eq .Res "bug"}}
<p>Showing the buggy Go resource at step {{.Step}}. The table on the right is that replay.</p>
{{else}}
<p>Showing the original Go resource at step {{.Step}}. The table on the right is that replay.</p>
{{end}}
{{if eq .Res "bug"}}
<p class="small">Recorded buggy copy used for the replay:</p>
<pre>func Accept(token, high uint64) bool {
	return true
}</pre>
{{end}}
<p class="small muted">In both modes the Quint model is the unchanged specification. The same 12-step schedule is replayed against the real Go resource.</p>
</div>
<div>
<p class="row">
{{if gt .Step 0}}<a class="btn secondary" href="/?res={{.Res}}&amp;step={{sub .Step 1}}#stop-4">Previous</a>{{end}}
{{if lt .Step (sub (len .Trace.Steps) 1)}}<a class="btn secondary" href="/?res={{.Res}}&amp;step={{add .Step 1}}#stop-4">Next</a>{{end}}
<a class="btn secondary" href="/?res={{.Res}}&amp;step=12#stop-4">Jump to step 12 (delayed write arrives)</a>
</p>
<div class="lanes">
{{range .Trace.Steps}}
<div class="event {{if eq .Index $.Step}}now{{end}} {{if and (eq $.Res "bug") (eq .Index $.B.Messages.FirstDiff) (not $.RowsMatch)}}diff{{end}}">
<p class="small"><span class="mono">{{.Index}}</span> {{stepLabel .Index}}
{{if and (eq $.Res "bug") (eq .Index 12) (not $.RowsMatch)}}<span class="status run"><i class="ring"></i>first difference</span>{{end}}
{{if and (eq $.Res "orig") (eq .Index 12)}}<span class="status ok"><i class="ring"></i>delayed write rejected</span>{{end}}</p>
{{if eq .Index $.Step}}<p class="small">fence {{.High}}, writes {{.Writes}}, rejections {{.Rejected}}</p>{{end}}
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
{{if .RowsMatch}}
<p class="small"><span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span> — At this step the buggy Go still matches the model. The difference appears at step 12.</p>
{{else}}
<p class="small"><span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span> — vergo replay exited 1 at step 12: Go accepted A's stale write and rolled the fence back from 2 to 1.</p>
{{end}}
{{else}}
<p class="small"><span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span> — Go matched the model in all 12 steps.</p>
{{end}}
</div>
</div>
<details {{if .ShowRecovery}}open{{end}}><summary>Resource crash and restart</summary>
<p>The recorded recovery schedule crashes and restarts the resource after token 2 is accepted. This model records the fence and each write decision. <a href="/?recovery=1&amp;step=12#stop-4">Show the 8-step recovery trace</a>.</p>
{{if .ShowRecovery}}
<p class="small"><span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span> — Go matched the model in all 8 steps.</p>
<ol class="small">{{range .Recovery}}<li><span class="mono">{{.Index}}</span> {{.Label}}. Fence {{.High}}. Decisions: {{.Decisions}}.</li>{{end}}</ol>
{{end}}
</details>
{{if eq .B.WAL.Choice "wal"}}
<details {{if .ShowWAL}}open{{end}}><summary>Optional: write-ahead log header</summary>
<p>This side example is not part of the lease. It checks a binary header encoder and decoder. <a href="/?wal=1&amp;step=12#stop-4">Show the WAL trial</a>.</p>
{{if .ShowWAL}}
<pre>{{(index .Excerpt "wal-header").Text}}</pre>
<table>
<thead><tr><th>Rule</th><th>linux/amd64</th><th>linux/386</th><th>assumptions</th></tr></thead>
<tbody>
{{range .WALRules}}
<tr><td><span class="mono">{{.Name}}</span></td><td>{{.Amd64}}</td><td>{{.I386}}</td><td>{{len .Assumptions}}</td></tr>
{{end}}
</tbody>
</table>
<p class="small"><span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span> These proofs rely on the recorded assumptions about slices and package variables.</p>
{{range .WALRules}}
<details><summary>{{.Name}} assumptions</summary>
<ul class="bullets">{{range .Assumptions}}<li>{{.}}</li>{{end}}</ul>
</details>
{{end}}
{{end}}
</details>
{{end}}
<div class="trust-box small">
{{if eq .Res "bug"}}
<p><strong>Checked:</strong> On this replay the buggy Go disagreed with the Quint model at step 12. The original Go matched the model on the delayed-write and recovery replays.</p>
{{else}}
<p><strong>Checked:</strong> The original Go resource matched the Quint model on the recorded delayed-write replay and the recorded recovery replay.</p>
{{end}}
<p><strong>Still trusted:</strong> Model tests are not proofs. They cover only events in the model and schedules that ran. Quint uses unbounded integers. Stop 3's Lean proof covered the uint64 boundary.</p>
</div>
<p>Every proof so far was checked by Lean, a large program you install and trust. Could the check itself be a small Go program you can read?</p>
</section>

<hr class="rule">

<section id="stop-5" class="stack">
<p class="eyebrow">Stop 5 · checker</p>
<h2>Recheck a proof in Go</h2>
<p>Lean is a large proof assistant. After a proof is found, you only need to trust a small checker. Vergo's experimental Go checker, the native track, writes a proof as a certificate: a short list of steps. A small Go program checks those steps.</p>
<p>The lease proofs in stop 3 were checked by Lean. This stop asks a different question: could a small Go program recheck a proof, so you do not have to trust all of Lean for that recheck? The same kind of check would later recheck the Accept and Next proofs. Today it only handles small arithmetic facts, so the demo uses one: Add64(x, y) - y == x. It does not emit certificates for Accept or Next yet. Lean remains the production check.</p>
<pre>{{(index .Excerpt "add64").Text}}
{{(index .Excerpt "rule-inverse64").Text}}</pre>
<p class="small"><span class="prov"><i class="mark mark-main"></i>on main</span> These two lines are the pinned example on plain integers (no slices, structs or pointers). The certificate was generated from that example.</p>
<div class="split">
<div>
<p>An obligation is the statement to be proved. Here it is stored as bytes, shown below as a numbered list of expressions. The checker confirms the certificate steps prove that statement. Click to run it.</p>
{{if not .Checked}}
<p class="small">No certificate has been checked yet. Check certificate runs the recorded proof. Damage a step changes one step and should be rejected. Restore certificate returns to the recorded proof.</p>
{{else if .CheckOK}}
<p class="small">This click ran the checker on the recorded certificate. The result is accepted.</p>
{{else}}
<p class="small">This click ran the checker on a changed or malformed certificate. The result is rejected.</p>
{{end}}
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
<p class="note small">A checked certificate shows the steps match the obligation, not that the obligation matches the Go source.</p>
{{end}}
<details><summary>Malformed cases</summary>
<p class="small">Each button sends a recorded bad certificate. The names are the test-case names. In those names, hypothesis means an assumption, and refl means a step that says something equals itself.</p>
{{range .B.Checker.Malformed}}
<form method="post" action="/checker"><button class="btn secondary" name="action" value="malformed:{{.Name}}">{{.Name}}</button></form>
{{end}}
</details>
</div>
<div class="card">
<p class="small">A step is one checked inference. Node numbers name expressions in the recorded obligation below. The names x and y are the two inputs of the Add64 example.</p>
{{if .Obligation}}<pre>{{.Obligation}}</pre>{{end}}
<ol>{{range .B.Checker.Steps}}<li>{{.Words}}</li>{{end}}</ol>
<p><a href="/?cert={{.Cert}}&amp;bytes=1#stop-5">Show certificate bytes</a></p>
{{if .ShowBytes}}<p class="small">Certificate bytes</p><pre>{{.CertBytes}}</pre>{{end}}
</div>
</div>
<div class="trust-box small">
{{if not .Checked}}
<p><strong>Not run yet.</strong> Click Check certificate to run the checker in this page.</p>
{{else if .CheckOK}}
<p><strong>Checked live in this page:</strong> the certificate steps prove the recorded obligation bytes.</p>
{{else}}
<p><strong>Checked live in this page:</strong> the checker rejected this certificate, so it does not prove the obligation.</p>
{{end}}
<p><strong>Still trusted:</strong> That those bytes came from the Go source, and that Lean can replay the same certificate. Neither is re-run here.</p>
</div>
<details>
<summary>Roadmap: native checker, 11 open PRs</summary>
<p>The native checker is the work of rechecking proofs in Go. No stage is marked live until its checker is copied into this page. vergo prove is not shown until N7 merges. Checked {{.B.NTrack.CheckedAt}}.</p>
<p class="small">In the list below, a wire format is the byte layout of a proof step. A scalar goal is a claim about plain integers or true-or-false values. A bit-vector is a fixed-width integer, the same idea as uint64. Induction means proving a loop by checking the start and then each repetition. An alias is a second name for the same storage.</p>
<ul class="list">
{{range .B.NTrack.Stages}}
<li class="card dash" style="display:block;margin:.5rem 0">
<p><strong>{{.Stage}}</strong> {{.Summary}}</p>
<p><span class="prov"><i class="mark mark-pr"></i>{{.State}}</span> <a href="{{.URL}}">#{{.Number}}</a></p>
</li>
{{end}}
</ul>
</details>
<p>The last stop says what each verdict guarantees, what you still trust, and how to run vergo on your own module.</p>
</section>

<hr class="rule">

<section id="stop-6" class="stack">
<p class="eyebrow">Stop 6 · try it</p>
<h2>What to run on Monday</h2>
<p>Run these from your module root.</p>
<div class="try">
<div class="card"><h3>1. Start with Go only</h3>
<pre>go install github.com/nickethier/vergo/cmd/vergo@latest
vergo scan
vergo try</pre>
<p class="small">Needs Go 1.26+. vergo scan suggests starter rules. vergo try prints passed or broken for each rule, without Lean. A successful vergo try prints passed for each rule. Stop 1 shows a recorded broken vergo try result and, after you pick Fixed return, a recorded proved vergo verify result.</p></div>
<div class="card"><h3>2. Add Lean and the agent skill</h3>
<pre>vergo setup
vergo verify ./...</pre>
<p class="small">vergo setup installs Lean 4.22.0 and writes a coding-agent skill into the module. vergo verify prints proved, broken, unproved, or blocked for each rule.</p></div>
<div class="card"><h3>3. Add a Quint model for events</h3>
<pre>vergo setup -quint
vergo connect
vergo verify</pre>
<p class="small">You or your coding agent describe message order, timers, or crashes in Quint. The <a href="https://github.com/nickethier/vergo/blob/{{.B.Commit}}/examples/distributed/fenced/verify/fenced.qnt">fenced lease model</a> is one starting point. vergo connect writes the Go test that replays runs against your code.</p></div>
</div>
<div class="card">
<h3>Prompt for your coding agent</h3>
<pre>Read the Vergo skill if it is in this module. Pick one function where a mistake would be expensive, such as a limit, a permission, a price or a state change. Write a RuleXxx function in a _test.go file that says what must be true. Run vergo try. If it finds a failing input, show me the input and say whether the code or the rule is wrong. Do not weaken the rule to make the check pass. If Lean is installed, run vergo verify ./... and report proved, broken, unproved or blocked for each rule.</pre>
</div>
<h3>What a verdict means</h3>
<table>
<thead><tr><th>Verdict</th><th>Meaning</th><th>Example from this tour</th></tr></thead>
<tbody>
<tr><td><span class="mono">proved</span></td><td>Lean checked a proof that the rule holds for every modeled input.</td><td>Fixed CanRefund. The WAL header rules are proved under the listed assumptions.</td></tr>
<tr><td><span class="mono">broken</span></td><td>vergo found a concrete input that breaks the rule.</td><td>Wrapping CanRefund: paid=1, refunded=1, amount=MaxUint64.</td></tr>
<tr><td><span class="mono">unproved</span></td><td>vergo found neither a proof nor a failing input.</td><td>None of the recorded tour runs ended unproved.</td></tr>
<tr><td><span class="mono">blocked</span></td><td>vergo cannot model the code the rule calls. vergo try can still test the rule.</td><td>None of the recorded tour runs were blocked.</td></tr>
<tr><td><span class="mono">model_proved</span></td><td>Lean checked the contract against the generated model, and the axiom audit passed.</td><td>Original Accept and Next in stop 3.</td></tr>
<tr><td><span class="mono">proof_error</span></td><td>Lean could not complete the proof of the unchanged contract. This is not a counterexample by itself.</td><td>The planted Accept and Next bugs in stop 3.</td></tr>
<tr><td><span class="mono">translation_validated</span></td><td>The generated Lean model agrees with the extracted IR. This does not prove the contract.</td><td>The original Accept and Next recordings.</td></tr>
</tbody>
</table>
<p>A Quint model test runs real Go code against event sequences from the model. A pass covers the runs that were tried. It is not a proof.</p>
<ul class="bullets">
<li>You still trust vergo's translation, the reviewed rule, contract, or model, Lean's pinned toolchain, and for models Quint plus the simulated clock and network.</li>
<li>An Assumes: line in a verify report names a library call or model limit that vergo did not prove and instead assumed. The WAL panel lists the recorded assumptions for that example.</li>
<li>Outside a rule proof: concurrency, databases, package initialization with side effects, reflection, unsafe, and the compiled binary.</li>
</ul>
<p><a href="https://github.com/nickethier/vergo/blob/{{.B.Commit}}/docs/guarantees.md">Full guarantees at the pinned commit</a></p>
<details>
<summary>Roadmap: modular contracts, 12 open PRs</summary>
<p>Modular contracts would check a function and the callers it reaches, without a separate rule for every caller. In the list below, a binding attaches a contract to a function. A scalar predicate is a yes-or-no condition on plain values. Lowering it means turning that condition into a statement to be proved. An obligation is that statement. Reconciles lowered occurrences means matching each translated call with the contract that should cover it.</p>
{{range .B.Contracts}}
<p><strong>{{.Stage}}</strong> {{.Summary}} <span class="prov"><i class="mark mark-pr"></i>{{.State}}</span> <a href="{{.URL}}">#{{.Number}}</a></p>
{{end}}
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
