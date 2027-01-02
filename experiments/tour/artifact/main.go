// Vergo tour: one scrolling page. Recorded results come from data/bundle.json.
// The certificate checker in this process is the live part.
package main

import (
	"context"
	_ "embed"
	"encoding/binary"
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
	"unicode/utf8"

	"github.com/nickethier/vergo/experiments/tour/artifact/certificate"
	"github.com/nickethier/vergo/experiments/tour/artifact/certificate/format"
	"github.com/nickethier/vergo/experiments/tour/artifact/logic"
	"miren.dev/proof/constrain"
)

//go:embed style.css
var css []byte

//go:embed data/bundle.json
var bundleJSON []byte

//go:embed data/lost-sync.itf.json
var recoveryITF []byte

//go:embed fenced/lease.go
var leaseSource string

//go:embed fenced/kernel/kernel.go
var kernelSource string

//go:embed fencedmiss/kernel/kernel.go
var missKernelSource string

//go:embed data/guide-corpus.json
var guideCorpusJSON []byte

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
	Missed  bool    `json:"missed"`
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

type tourState struct {
	Refund  string
	Stage   string
	Fn      string
	Ver     string
	Res     string
	Step    int
	Cert    string
	Pause   string
	Acquire string
	Fence   string
	Edit    string
	Stop    string
}

type pageData struct {
	B bundle
	tourState
	ShowRecovery bool
	ShowWAL      bool
	ShowBytes    bool
	CheckWord    string
	CheckOK      bool
	CheckMsg     string
	CheckExplain string
	Checked      bool
	Excerpt      map[string]excerpt
	Proof        proofCase
	FnSource     string
	SourceHTML   template.HTML
	Diagram      template.HTML
	IR           string
	Obligation   string
	CertBytes    string
	Steps        []certStep
	OtherGoal    bool
	ResultDelay  string
	Trace        traceView
	Cur          step
	CommitShort  string
	RowsMatch    bool
	WALRules     []walRule
	Recovery     []recoveryRow
	Lease        leaseRun
	LeaseErr     string
	LeaseSource  string
	KernelSource string
	MissKernel   string
	GuideOn      bool
	Guide        guideAnswer
	HasGuide     bool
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
	loadGuide()
	page = template.Must(template.New("page").Funcs(template.FuncMap{
		"short":        shortCommit,
		"add":          func(a, b int) int { return a + b },
		"sub":          func(a, b int) int { return a - b },
		"stepLabel":    stepLabel,
		"tint":         tint,
		"tintChanged":  tintChanged,
		"guideAsk":     guideAsk,
		"guideExplain": guideExplain,
	}).Parse(pageHTML))

	mux := http.NewServeMux()
	mux.HandleFunc("GET /{$}", index)
	mux.HandleFunc("GET /health", func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "text/plain; charset=utf-8")
		w.Write([]byte("ok\n"))
	})
	mux.HandleFunc("GET /style.css", func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "text/css; charset=utf-8")
		w.Write(css)
	})
	mux.HandleFunc("GET /favicon.ico", func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "image/svg+xml")
		w.Write([]byte(`<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 16 16"><rect width="16" height="16" fill="#020e38"/><path d="M3 8h10" stroke="#1de8e4" stroke-width="2"/></svg>`))
	})
	mux.HandleFunc("POST /checker", checker)
	mux.HandleFunc("POST /guide", guideAskPost)
	mux.HandleFunc("POST /guide/explain", guideExplainPost)
	mux.HandleFunc("GET /guide/models", guideModels)
	mux.HandleFunc("GET /checker", func(w http.ResponseWriter, r *http.Request) {
		http.Redirect(w, r, "/?cert="+url.QueryEscape(knownCert(r.URL.Query().Get("cert")))+"#checker-steps", http.StatusSeeOther)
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
		tourState:    parseTourState(q.Get),
		ShowRecovery: q.Get("recovery") == "1",
		ShowWAL:      q.Get("wal") == "1",
		ShowBytes:    q.Get("bytes") == "1",
		Excerpt:      map[string]excerpt{},
		CommitShort:  shortCommit(tour.Commit),
	}
	d.LeaseSource = leaseSource
	d.KernelSource = kernelSource
	d.MissKernel = missKernelSource
	lease, err := runLease(leaseSwitch{Pause: d.Pause == "yes", Acquire: d.Acquire == "yes", Fence: d.Fence == "on", Edit: d.Edit == "miss"})
	if err != nil {
		d.LeaseErr = err.Error()
	}
	d.Lease = lease
	d.GuideOn = guideOn()
	if ans, ok := loadGuideAnswer(q.Get("guide")); ok {
		d.Guide = ans
		d.HasGuide = true
	}
	for _, ex := range tour.Excerpts {
		d.Excerpt[ex.ID] = ex
	}
	d.Proof = findProof(d.Fn, d.Ver)
	d.FnSource = selectedFunc(d.Proof.Source, d.Proof.Func)
	d.SourceHTML = highlightSource(d.FnSource, highlightNeedle(d.Fn, d.Ver))
	d.IR = readableJSON(tour.Pipeline.ExtractJSON)
	d.Obligation = obligationTree(d.Cert)
	d.CertBytes = certBytes(d.Cert)
	d.Steps = certSteps(d.Cert)
	d.OtherGoal = otherGoal(d.Cert)
	d.ResultDelay = fmt.Sprintf("%.1fs", 0.3*float64(len(d.Steps)+3))
	if d.Res == "bug" {
		d.Trace = tour.Messages.BuggyGo
	} else {
		d.Trace = tour.Messages.Original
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
	d.Diagram = sequenceSVG(d.Step, d.Res, d.RowsMatch)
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
	http.Redirect(w, r, "/?cert="+url.QueryEscape(cert)+"#checker-steps", http.StatusSeeOther)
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

func otherGoal(cert string) bool {
	if !strings.HasPrefix(cert, "malformed:") {
		return false
	}
	name := strings.TrimPrefix(cert, "malformed:")
	for _, m := range tour.Checker.Malformed {
		if m.Name == name {
			return m.ObligationHex != tour.Checker.ObligationHex
		}
	}
	return false
}

func certSteps(cert string) []certStep {
	wire, err := hex.DecodeString(certBytes(cert))
	if err != nil {
		return nil
	}
	steps, err := decodeCertSteps(wire)
	if err != nil {
		return nil
	}
	return steps
}

func decodeCertSteps(wire []byte) ([]certStep, error) {
	if len(wire) < format.HeaderSize || string(wire[:len(format.Domain)]) != format.Domain {
		return nil, fmt.Errorf("bad certificate header")
	}
	count := binary.BigEndian.Uint32(wire[len(format.Domain)+4+32 : format.HeaderSize])
	body := wire[format.HeaderSize:]
	var steps []certStep
	for i := uint32(0); i < count; i++ {
		if len(body) < 5 {
			return nil, fmt.Errorf("short step %d", i)
		}
		tag, a := body[0], binary.BigEndian.Uint32(body[1:5])
		body = body[5:]
		var extra uint32
		if tag == format.Trans || tag == format.EqTrue {
			if len(body) < 4 {
				return nil, fmt.Errorf("missing operand at step %d", i)
			}
			extra = binary.BigEndian.Uint32(body)
			body = body[4:]
		}
		steps = append(steps, certStep{Index: int(i), Tag: certTag(tag), Words: certWords(tag, a, extra), A: a, B: extra})
	}
	return steps, nil
}

func certTag(tag byte) string {
	switch tag {
	case format.Assume:
		return "assume"
	case format.Refl:
		return "refl"
	case format.Symm:
		return "symm"
	case format.Trans:
		return "trans"
	case format.DoubleNot:
		return "doubleNot"
	case format.Cancel:
		return "cancel"
	case format.EqTrue:
		return "eqTrue"
	default:
		return fmt.Sprintf("tag-%d", tag)
	}
}

func certWords(tag byte, a, b uint32) string {
	switch tag {
	case format.Assume:
		return fmt.Sprintf("Take assumption %d as true.", a)
	case format.Refl:
		return fmt.Sprintf("Node %d equals itself.", a)
	case format.Symm:
		return fmt.Sprintf("Reverse the equality from step %d.", a)
	case format.Trans:
		return fmt.Sprintf("Join the equalities from steps %d and %d.", a, b)
	case format.DoubleNot:
		return fmt.Sprintf("Cancel a double negation at node %d.", a)
	case format.Cancel:
		return fmt.Sprintf("Cancel the matching add and subtract at node %d.", a)
	case format.EqTrue:
		return fmt.Sprintf("The equality at node %d holds because of step %d.", a, b)
	default:
		return fmt.Sprintf("Unknown rule %d.", tag)
	}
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

func highlightNeedle(fn, ver string) string {
	switch {
	case fn == "accept" && ver == "bug":
		return "token <= high"
	case fn == "accept" && ver == "miss":
		return "token == 4 && high == 4"
	case fn == "next" && ver == "bug":
		return "\t\treturn epoch + 1"
	case fn == "next" && ver == "miss":
		return "epoch == 5"
	}
	return ""
}

func highlightSource(src, needle string) template.HTML {
	var b strings.Builder
	for _, line := range strings.Split(src, "\n") {
		changed := needle != "" && strings.Contains(line, needle) && !(needle == "return epoch" && strings.Contains(line, "return epoch + 1"))
		if changed {
			before, after, _ := strings.Cut(line, needle)
			b.WriteString(`<span class="changed-line"><span class="gutter">+</span>`)
			b.WriteString(string(tintLang(before, "go")))
			b.WriteString(`<span class="changed">`)
			b.WriteString(string(tintLang(needle, "go")))
			b.WriteString(`</span>`)
			b.WriteString(string(tintLang(after, "go")))
			b.WriteString("</span>\n")
			continue
		}
		b.WriteString(string(tintLang(line, "go")))
		b.WriteByte('\n')
	}
	return template.HTML(b.String())
}

func tint(src, lang string) template.HTML {
	return tintLines(src, lang)
}

func tintChanged(src, needle, lang string) template.HTML {
	lines := strings.Split(src, "\n")
	var b strings.Builder
	for i, line := range lines {
		if needle != "" && strings.Contains(line, needle) {
			before, after, _ := strings.Cut(line, needle)
			b.WriteString(`<span class="changed-line">`)
			b.WriteString(string(tintLang(before, lang)))
			b.WriteString(`<span class="changed">`)
			b.WriteString(string(tintLang(needle, lang)))
			b.WriteString(`</span>`)
			b.WriteString(string(tintLang(after, lang)))
			b.WriteString("</span>")
		} else {
			b.WriteString(string(tintLang(line, lang)))
		}
		if i < len(lines)-1 {
			b.WriteByte('\n')
		}
	}
	return template.HTML(b.String())
}

func tintLines(src, lang string) template.HTML {
	lines := strings.Split(src, "\n")
	var b strings.Builder
	for i, line := range lines {
		b.WriteString(string(tintLang(line, lang)))
		if i < len(lines)-1 {
			b.WriteByte('\n')
		}
	}
	return template.HTML(b.String())
}

func tintLang(src, lang string) template.HTML {
	var b strings.Builder
	i := 0
	for i < len(src) {
		if lang != "json" && strings.HasPrefix(src[i:], "//") {
			j := strings.IndexByte(src[i:], '\n')
			if j < 0 {
				j = len(src) - i
			}
			b.WriteString(`<span class="c">`)
			b.WriteString(template.HTMLEscapeString(src[i : i+j]))
			b.WriteString(`</span>`)
			i += j
			continue
		}
		if lang == "lean" && strings.HasPrefix(src[i:], "--") {
			j := strings.IndexByte(src[i:], '\n')
			if j < 0 {
				j = len(src) - i
			}
			b.WriteString(`<span class="c">`)
			b.WriteString(template.HTMLEscapeString(src[i : i+j]))
			b.WriteString(`</span>`)
			i += j
			continue
		}
		if src[i] == '"' || (lang == "go" && src[i] == '`') {
			quote := src[i]
			j := i + 1
			for j < len(src) {
				if src[j] == '\\' && quote == '"' && j+1 < len(src) {
					j += 2
					continue
				}
				if src[j] == quote {
					j++
					break
				}
				j++
			}
			b.WriteString(`<span class="s">`)
			b.WriteString(template.HTMLEscapeString(src[i:j]))
			b.WriteString(`</span>`)
			i = j
			continue
		}
		if src[i] >= '0' && src[i] <= '9' && (i == 0 || !isIdent(src[i-1])) {
			j := i + 1
			for j < len(src) && ((src[j] >= '0' && src[j] <= '9') || src[j] == '_') {
				j++
			}
			b.WriteString(`<span class="n">`)
			b.WriteString(src[i:j])
			b.WriteString(`</span>`)
			i = j
			continue
		}
		if isIdentStart(src[i]) {
			j := i + 1
			for j < len(src) && isIdent(src[j]) {
				j++
			}
			word := src[i:j]
			if keyword(lang, word) {
				b.WriteString(`<span class="k">`)
				b.WriteString(word)
				b.WriteString(`</span>`)
			} else if lang == "out" {
				switch word {
				case "proved", "passed", "accepted", "model_proved", "translation_validated":
					b.WriteString(`<span class="v-ok">`)
					b.WriteString(word)
					b.WriteString(`</span>`)
				case "broken", "rejected", "proof_error", "failed":
					b.WriteString(`<span class="v-bad">`)
					b.WriteString(word)
					b.WriteString(`</span>`)
				default:
					b.WriteString(template.HTMLEscapeString(word))
				}
			} else {
				b.WriteString(template.HTMLEscapeString(word))
			}
			i = j
			continue
		}
		_, size := utf8.DecodeRuneInString(src[i:])
		if size < 1 {
			size = 1
		}
		b.WriteString(template.HTMLEscapeString(src[i : i+size]))
		i += size
	}
	return template.HTML(b.String())
}

func isIdentStart(c byte) bool {
	return c == '_' || (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z')
}

func isIdent(c byte) bool {
	return isIdentStart(c) || (c >= '0' && c <= '9')
}

func keyword(lang, word string) bool {
	var set string
	switch lang {
	case "go":
		set = " break case chan const continue default defer else fallthrough for func go goto if import interface map package range return select struct switch type var true false nil "
	case "lean":
		set = " def theorem lemma example by intro exact apply rw simp have let fun match with do if then else where structure inductive class instance axiom variable namespace open section end "
	case "quint":
		set = " module import export const var pure def action temporal val if else and or not iff all any "
	default:
		return false
	}
	return strings.Contains(set, " "+word+" ")
}

func sequenceSVG(step int, res string, rowsMatch bool) template.HTML {
	const (
		width    = 520
		top      = 36
		rowH     = 34
		issuer   = 70
		clientA  = 190
		clientB  = 310
		resource = 440
	)
	height := top + 13*rowH + 16
	var b strings.Builder
	fmt.Fprintf(&b, `<svg class="seq" viewBox="0 0 %d %d" width="100%%" role="img" aria-label="Lease message flow through step %d">`, width, height, step)
	lanes := []struct {
		x    int
		name string
	}{{issuer, "issuer"}, {clientA, "A"}, {clientB, "B"}, {resource, "resource"}}
	for _, ln := range lanes {
		fmt.Fprintf(&b, `<text x="%d" y="16" text-anchor="middle">%s</text>`, ln.x, ln.name)
		fmt.Fprintf(&b, `<line class="lane" x1="%d" y1="24" x2="%d" y2="%d"/>`, ln.x, ln.x, height-8)
	}
	type arrow struct {
		at       int
		from, to int
		label    string
		delay    bool
	}
	arrows := []arrow{
		{1, clientA, issuer, "acquire A", false},
		{2, issuer, clientA, "token 1", false},
		{7, clientB, issuer, "acquire B", false},
		{8, issuer, clientB, "token 2", false},
		{11, clientB, resource, "B write", false},
	}
	yOf := func(i int) int { return top + i*rowH }
	drawn := 0
	for _, ar := range arrows {
		if ar.at > step {
			continue
		}
		drawn++
		y := yOf(ar.at)
		fmt.Fprintf(&b, `<line class="msg m%d" x1="%d" y1="%d" x2="%d" y2="%d"/>`, drawn, ar.from, y, ar.to, y)
		fmt.Fprintf(&b, `<text class="lbl m%d" x="%d" y="%d" text-anchor="middle">%s</text>`, drawn, (ar.from+ar.to)/2, y-5, ar.label)
	}
	if step >= 4 {
		y1 := yOf(4)
		fmt.Fprintf(&b, `<text class="lbl packet" x="%d" y="%d">packet 3 leaves</text>`, clientA+8, y1-5)
		end := step
		if end > 12 {
			end = 12
		}
		y2 := yOf(end)
		fmt.Fprintf(&b, `<line class="msg delay packet" x1="%d" y1="%d" x2="%d" y2="%d"/>`, clientA+16, y1, clientA+16, y2)
		if step >= 12 {
			fmt.Fprintf(&b, `<line class="msg delay packet" x1="%d" y1="%d" x2="%d" y2="%d"/>`, clientA+16, yOf(12), resource-10, yOf(12))
		} else {
			fmt.Fprintf(&b, `<line class="msg delay packet" x1="%d" y1="%d" x2="%d" y2="%d"/>`, clientA+16, y2, resource-10, y2)
		}
	}
	if step >= 6 {
		y := yOf(6)
		fmt.Fprintf(&b, `<line class="now lease" x1="24" y1="%d" x2="%d" y2="%d"/>`, y, width-16, y)
		fmt.Fprintf(&b, `<text class="lbl lease" x="28" y="%d">lease expires</text>`, y-5)
	}
	if step >= 12 {
		y := yOf(12)
		cls := "ok"
		label := "rejected"
		if res == "bug" && !rowsMatch {
			cls = "bad"
			label = "accepted"
		}
		fmt.Fprintf(&b, `<line class="msg delay %s arrive" x1="%d" y1="%d" x2="%d" y2="%d"/>`, cls, clientA, y, resource, y)
		fmt.Fprintf(&b, `<text class="lbl %s arrive" x="%d" y="%d" text-anchor="middle">packet 3 %s</text>`, cls, (clientA+resource)/2, y-10, label)
	}
	y := yOf(step)
	fmt.Fprintf(&b, `<line class="now" x1="16" y1="%d" x2="%d" y2="%d"/>`, y+10, width-12, y+10)
	fmt.Fprintf(&b, `<text class="lbl step" x="%d" y="%d">step %d</text>`, width-62, y+22, step)
	b.WriteString(`</svg>`)
	return template.HTML(b.String())
}

func findProof(fn, ver string) proofCase {
	wantFn := "Accept"
	if fn == "next" {
		wantFn = "Next"
	}
	for _, c := range tour.Proofs.Cases {
		if c.Func != wantFn {
			continue
		}
		switch ver {
		case "miss":
			if c.Missed {
				return c
			}
		case "bug":
			if c.Mutant && !c.Missed {
				return c
			}
		default:
			if !c.Mutant {
				return c
			}
		}
	}
	return proofCase{}
}

func parseTourState(get func(string) string) tourState {
	s := tourState{
		Refund:  pick(get("refund"), "wrap", "fixed"),
		Stage:   pick(get("stage"), "go", "ssa", "lean", "result"),
		Fn:      pick(get("fn"), "accept", "next"),
		Ver:     pick(get("ver"), "orig", "bug", "miss"),
		Res:     pick(get("res"), "orig", "bug"),
		Cert:    knownCert(get("cert")),
		Pause:   pick(get("pause"), "yes", "no"),
		Acquire: pick(get("acquire"), "yes", "no"),
		Fence:   pick(get("fence"), "on", "off"),
		Edit:    pick(get("edit"), "orig", "miss"),
		Stop:    pick(get("stop"), "0", "1", "2", "3", "4", "5", "6"),
	}
	steps := tour.Messages.Original.Steps
	if s.Res == "bug" {
		steps = tour.Messages.BuggyGo.Steps
	}
	maxStep := 0
	if n := len(steps); n > 0 {
		maxStep = n - 1
	}
	if get("step") == "" {
		s.Step = clampStep(tour.Messages.FirstDiff, maxStep)
	} else {
		s.Step = clampStep(atoi(get("step")), maxStep)
	}
	return s
}

func knownCert(v string) string {
	switch v {
	case "", "valid", "damaged", "check", "restore":
		return v
	}
	name := strings.TrimPrefix(v, "malformed:")
	for _, m := range tour.Checker.Malformed {
		if name == m.Name {
			return "malformed:" + m.Name
		}
	}
	return ""
}

func (s tourState) query() url.Values {
	q := url.Values{}
	q.Set("refund", s.Refund)
	q.Set("stage", s.Stage)
	q.Set("fn", s.Fn)
	q.Set("ver", s.Ver)
	q.Set("res", s.Res)
	q.Set("step", strconv.Itoa(s.Step))
	q.Set("cert", s.Cert)
	q.Set("pause", s.Pause)
	q.Set("acquire", s.Acquire)
	q.Set("fence", s.Fence)
	q.Set("edit", s.Edit)
	q.Set("stop", s.Stop)
	return q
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

// clampStep keeps a replay step inside the recorded range.
// A step below 0 becomes 0. A step past the last recorded step becomes that last step.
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
<link rel="icon" href="data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 16 16'%3E%3Crect width='16' height='16' fill='%23020e38'/%3E%3Cpath d='M3 8h10' stroke='%231de8e4' stroke-width='2'/%3E%3C/svg%3E">
</head><body>
<header class="hero">
<div class="wrap hero-grid">
<div>
<p class="eyebrow">a tour of vergo</p>
<h1>Verify what your agent wrote, <span class="accent">in Go.</span></h1>
<p class="lede">Your coding agent just wrote a distributed lease service in Go. The unit tests pass. How do you know an arithmetic edge case or a delayed write from an expired client can't corrupt your storage?</p>
<p>The tour shows two kinds of check. A proof checks one Go function for every value of its input types, such as every uint64. A model test checks that events across machines follow a short description. Lean checks the proofs. You write no Lean.</p>
<p class="row"><a class="btn" href="#stop-0">Start the tour</a> <a class="btn secondary" href="#stop-6">Try it on your code</a></p>
<p class="legend small">
<span class="prov"><i class="mark mark-main"></i>on main</span>
<span class="prov"><i class="mark mark-pr"></i>open PR</span>
<span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span>
<span class="prov"><i class="mark mark-live"></i>checked live in this page</span>
</p>
<p class="small muted">The lease is the running example. Stop 0 runs the real fenced package. Stop 1 is a 60-second warm-up on a bug that go test misses.</p>
</div>
<svg class="hero-flow" viewBox="0 0 280 220" role="img" aria-label="Go source, simplified Go, Lean model, result">
<rect x="16" y="8" width="248" height="36" rx="10" fill="#0c1d55" stroke="#1de8e4"/>
<text x="140" y="31" text-anchor="middle" fill="#fef5e4" font-size="14">Go source</text>
<line x1="140" y1="44" x2="140" y2="58" stroke="#1de8e4" stroke-width="2"/>
<rect x="16" y="58" width="248" height="36" rx="10" fill="#0c1d55" stroke="#1de8e4"/>
<text x="140" y="81" text-anchor="middle" fill="#fef5e4" font-size="14">simplified Go</text>
<line x1="140" y1="94" x2="140" y2="108" stroke="#1de8e4" stroke-width="2"/>
<rect x="16" y="108" width="248" height="36" rx="10" fill="#0c1d55" stroke="#ffd59a"/>
<text x="140" y="131" text-anchor="middle" fill="#fef5e4" font-size="14">Lean model</text>
<line x1="140" y1="144" x2="140" y2="158" stroke="#ff7a66" stroke-width="2"/>
<rect x="16" y="158" width="248" height="36" rx="10" fill="#0c1d55" stroke="#ff7a66"/>
<text x="140" y="181" text-anchor="middle" fill="#fef5e4" font-size="14">result</text>
</svg>
</div>
</header>
<nav class="stops" aria-label="Stops">
<div class="wrap">
<a href="#stop-0"><span class="sn">0</span> Lease</a>
<a href="#stop-1"><span class="sn">1</span> Warm-up</a>
<a href="#stop-2"><span class="sn">2</span> Pipeline</a>
<a href="#stop-3"><span class="sn">3</span> Proofs</a>
<a href="#stop-4"><span class="sn">4</span> Messages</a>
<a href="#stop-5"><span class="sn">5</span> Checker</a>
<a href="#stop-6"><span class="sn">6</span> Try it</a>
</div>
</nav>
<main>

<section id="stop-0" class="stack stop stop-0">
<div class="wrap stack">
<div class="stop-head"><span class="stop-num" aria-hidden="true">0</span><div><p class="eyebrow">Stop 0 · live run</p>
<h2>Watch a stale write hit storage</h2></div></div>
<p>A lease lets one client write. The issuer gives that client a token, a number for the current lease. Storage keeps the highest token it has accepted. A paused client can still send an old token after the lease expires.</p>
<p>Accept decides whether a token is new enough. Protect calls Accept before it stores a write.</p>
<figure class="code go"><figcaption><span class="lang">Go</span> · Accept, pinned commit</figcaption><pre>func Accept(token, high uint64) bool {
	return token &gt; 0 &amp;&amp; token &gt;= high
}</pre></figure>
<figure class="code go"><figcaption><span class="lang">Go</span> · Protect, pinned commit</figcaption><pre>if kernel.Accept(token, r.High) {
	r.High = token
	r.Writes++
} else {
	r.Rejected++
}</pre></figure>
<p class="small"><span class="prov"><i class="mark mark-live"></i>live run of the real fenced package at {{.CommitShort}}, driven by a tour harness. One run is one schedule, not a proof.</span></p>
<p>With fencing off, the tour swaps in a handler that accepts every write. The harness records the stored value after each accepted write. The real resource stores only the high token and the counters.</p>
{{if and (eq .Pause "yes") (eq .Acquire "yes") (eq .Fence "on")}}<p class="prompt"><a href="/?pause=yes&amp;acquire=yes&amp;fence=off&amp;edit={{.Edit}}#lease-verdict">Try turning fencing off</a></p>{{end}}
{{if eq .Edit "orig"}}<p class="prompt"><a href="/?pause={{.Pause}}&amp;acquire={{.Acquire}}&amp;fence={{.Fence}}&amp;edit=miss#lease-verdict">Try the Accept edit</a></p>{{end}}
<div class="lease-play">
<div class="card anchor lease-switches" id="lease-controls">
<p>Choose the schedule. Each choice runs again on the server.</p>
<div class="switch-grid">
<p class="row">
<a class="btn {{if eq .Pause "yes"}}{{else}}secondary{{end}}" {{if eq .Pause "yes"}}aria-current="true"{{end}} href="/?pause=yes&amp;acquire={{.Acquire}}&amp;fence={{.Fence}}&amp;edit={{.Edit}}#lease-verdict">A pauses: yes</a>
<a class="btn {{if eq .Pause "no"}}{{else}}secondary{{end}}" {{if eq .Pause "no"}}aria-current="true"{{end}} href="/?pause=no&amp;acquire={{.Acquire}}&amp;fence={{.Fence}}&amp;edit={{.Edit}}#lease-verdict">A pauses: no</a>
</p>
<p class="row">
<a class="btn {{if eq .Acquire "yes"}}{{else}}secondary{{end}}" {{if eq .Acquire "yes"}}aria-current="true"{{end}} href="/?pause={{.Pause}}&amp;acquire=yes&amp;fence={{.Fence}}&amp;edit={{.Edit}}#lease-verdict">B acquires: yes</a>
<a class="btn {{if eq .Acquire "no"}}{{else}}secondary{{end}}" {{if eq .Acquire "no"}}aria-current="true"{{end}} href="/?pause={{.Pause}}&amp;acquire=no&amp;fence={{.Fence}}&amp;edit={{.Edit}}#lease-verdict">B acquires: no</a>
</p>
<p class="row">
<a class="btn {{if eq .Fence "on"}}{{else}}secondary{{end}}" {{if eq .Fence "on"}}aria-current="true"{{end}} href="/?pause={{.Pause}}&amp;acquire={{.Acquire}}&amp;fence=on&amp;edit={{.Edit}}#lease-verdict">Fencing: on</a>
<a class="btn {{if eq .Fence "off"}}{{else}}secondary{{end}}" {{if eq .Fence "off"}}aria-current="true"{{end}} href="/?pause={{.Pause}}&amp;acquire={{.Acquire}}&amp;fence=off&amp;edit={{.Edit}}#lease-verdict">Fencing: off</a>
</p>
<p class="row">
<a class="btn {{if eq .Edit "orig"}}{{else}}secondary{{end}}" {{if eq .Edit "orig"}}aria-current="true"{{end}} href="/?pause={{.Pause}}&amp;acquire={{.Acquire}}&amp;fence={{.Fence}}&amp;edit=orig#lease-verdict">Original Accept</a>
<a class="btn {{if eq .Edit "miss"}}{{else}}secondary{{end}}" {{if eq .Edit "miss"}}aria-current="true"{{end}} href="/?pause={{.Pause}}&amp;acquire={{.Acquire}}&amp;fence={{.Fence}}&amp;edit=miss#lease-verdict">Accept edit</a>
</p>
</div>
{{if not .LeaseErr}}<p class="lease-now anchor" id="lease-verdict"><span class="status {{if .Lease.Intact}}ok{{else}}bad{{end}}"><i class="ring"></i>{{.Lease.Verdict}}</span> {{.Lease.Value}}</p>{{end}}
</div>
<div class="card lease-out">
{{if .LeaseErr}}<p class="status bad"><i class="ring"></i>The live run failed: {{.LeaseErr}}</p>
{{else}}
<button class="btn secondary replay" type="button" data-replay="lease" aria-label="Replay lease trace">Replay lease trace</button>
<ol class="lease-trace">
{{range .Lease.Steps}}
<li class="{{if .Stale}}stale{{end}}">{{.Line}}</li>
{{end}}
</ol>
<div class="verdict-panel {{if .Lease.Intact}}intact{{else}}corrupt{{end}}">
<p><span class="status {{if .Lease.Intact}}ok{{else}}bad{{end}}"><i class="ring"></i>{{.Lease.Verdict}}</span></p>
<p>{{.Lease.Explain}}</p>
<p class="small">Stored value: {{.Lease.Value}}. High token {{.Lease.High}}, writes {{.Lease.Writes}}, rejected {{.Lease.Rejected}}.</p>
{{if eq .Edit "miss"}}
<figure class="code go is-changed"><figcaption><span class="lang">Go</span> · Accept edit</figcaption>
<pre>func Accept(token, high uint64) bool {
	return token &gt; 0 &amp;&amp; token &gt;= high <span class="changed">&amp;&amp; !(token == 4 &amp;&amp; high == 4)</span>
}</pre>
</figure>
<p><a href="/?fn=accept&amp;ver=miss#proof-controls">See this edit checked in stop 3</a></p>
{{end}}
</div>
{{end}}
</div>
</div>
<details><summary>Full package source · {{.CommitShort}}</summary>
<p class="small">Pinned commit {{.B.Commit}}. lease.go differs only in the import path. The Accept edit is the stop 3 missed edit, not a file from the pin. <a href="https://github.com/nickethier/vergo/blob/{{.B.Commit}}/examples/distributed/fenced/lease.go">lease.go at the pin</a> · <a href="https://github.com/nickethier/vergo/blob/{{.B.Commit}}/examples/distributed/fenced/kernel/kernel.go">kernel.go at the pin</a></p>
<pre>{{tint .LeaseSource "go"}}</pre>
<pre>{{tint .KernelSource "go"}}</pre>
{{if eq .Edit "miss"}}<pre>{{tint .MissKernel "go"}}</pre>{{end}}
</details>
<p>This run tried one schedule. A proof checks Accept against the contract for every modeled input.{{if eq .Edit "miss"}} Stop 3 checks the same Accept edit, which passes go test but fails that proof.{{end}} <a href="#stop-1">Go to stop 1</a></p>
{{guideExplain "stop0-trace" .}}
{{guideAsk "0" .}}
</div>
</section>

<section id="stop-1" class="stack stop stop-1">
<div class="wrap stack">
<div class="stop-head"><span class="stop-num" aria-hidden="true">1</span><div><p class="eyebrow">Stop 1 · warm-up</p>
<h2>A bug your unit tests miss</h2></div></div>
<p>A smaller function first, so you can see the tools before the lease comes back in stop 3. Both refund versions pass go test. A Go rule is a function named RuleXxx in a _test.go file. It returns true when the property holds. vergo try looks for an input that makes it return false. vergo verify tries to prove that no such input exists.</p>
<div class="card split watch anchor {{if eq .Refund "wrap"}}is-changed{{end}}" id="refund-controls">
<div>
<p>Toggle the return. The rule and the unit tests stay unchanged.</p>
<p class="row">
<a class="btn {{if eq .Refund "wrap"}}{{else}}secondary{{end}}" {{if eq .Refund "wrap"}}aria-current="true"{{end}} href="/?refund=wrap#refund-controls">Wrapping return (buggy)</a>
<a class="btn {{if eq .Refund "fixed"}}{{else}}secondary{{end}}" {{if eq .Refund "fixed"}}aria-current="true"{{end}} href="/?refund=fixed#refund-controls">Fixed return</a>
</p>
<figure class="code go {{if eq .Refund "wrap"}}is-changed{{end}}"><figcaption><span class="lang">Go</span> · pay.go</figcaption>
{{if eq .Refund "wrap"}}
<pre>{{tintChanged .B.Refund.WrapSource "refunded+amount" "go"}}</pre>
<p class="small">The overflowing expression is <span class="changed">refunded+amount</span> in that return.</p>
{{else}}
<pre>{{tint .B.Refund.FixedSource "go"}}</pre>
{{end}}
</figure>
<details><summary>See RuleCanRefund and TestCanRefund</summary>
<p class="small">The if refunded &gt; paid { return true } guard skips impossible starting states, so the rule only checks valid payments.</p>
<pre>{{tint .B.Refund.Rule "go"}}</pre>
</details>
</div>
<div>
{{if eq .Refund "wrap"}}
<p>This selection is the wrapping return. go test passed. vergo try found a breaking input.</p>
<p>go test: <span class="status ok"><i class="ring"></i>passed</span> <span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span></p>
<pre class="prose">{{tint .B.Refund.WrapTests.Stdout "out"}}</pre>
{{guideExplain "stop1-gotest" .}}
<p>vergo try: <span class="status bad"><i class="ring"></i>broken</span> <span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span></p>
<pre class="prose">{{tint .B.Refund.WrapTry.Stdout "out"}}</pre>
{{guideExplain "stop1-try" .}}
<div class="table-scroll"><table>
<thead><tr><th>paid</th><th>refunded</th><th>amount</th></tr></thead>
<tbody><tr><td class="num">1</td><td class="num">1</td><td class="num">18446744073709551615</td></tr></tbody>
</table></div>
<p>refunded + amount overflows uint64 and wraps to 0, so CanRefund approves a massive refund. The unit tests never tried amount = MaxUint64.</p>
{{else}}
<p>This selection is the fixed return. go test still passed. vergo verify proved the rule.</p>
<p>go test: <span class="status ok"><i class="ring"></i>passed</span> <span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span></p>
<pre class="prose">{{tint .B.Refund.FixedTests.Stdout "out"}}</pre>
{{guideExplain "stop1-gotest" .}}
<p>vergo verify: <span class="status ok"><i class="ring"></i>proved</span> <span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span></p>
<pre class="prose">{{tint .B.Refund.FixedVerify.Stdout "out"}}</pre>
{{guideExplain "stop1-try" .}}
<p>Comparing without adding removes the wraparound. The recorded verify proved RuleCanRefund on linux/amd64.</p>
{{end}}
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
<p>You wrote no Lean, and vergo found an input your tests missed. Could it also prove that no such input exists? To see how, follow one function from the lease service through vergo's pipeline.</p>
{{else}}
<p>The fixed function is proved. Lean is the proof checker; you do not write Lean yourself. Next, follow one function from the lease service through the same pipeline, so you can see how ordinary Go becomes that proof.</p>
{{end}}
{{guideAsk "1" .}}
</div>
</section>

<hr class="rule">

<section id="stop-2" class="stack stop stop-2">
<div class="wrap stack">
<div class="stop-head"><span class="stop-num" aria-hidden="true">2</span><div><p class="eyebrow">Stop 2 · pipeline</p>
<h2>How Go becomes a proof</h2></div></div>
<p>The lease from stop 0 is the running example. Your agent wrote Accept and Next in ordinary Go.</p>
<svg class="roles" viewBox="0 0 640 150" width="100%" role="img" aria-label="Issuer grants tokens to clients A and B. A write from A is delayed. B writes to the resource.">
<rect class="hub" x="8" y="48" width="110" height="54" rx="8"/><text class="hub" x="63" y="70" text-anchor="middle">issuer</text><text class="hub" x="63" y="88" text-anchor="middle">tokens 1, 2</text>
<rect x="200" y="8" width="120" height="48" rx="8"/><text x="260" y="28" text-anchor="middle">client A</text><text x="260" y="44" text-anchor="middle">token 1</text>
<rect x="200" y="94" width="120" height="48" rx="8"/><text x="260" y="114" text-anchor="middle">client B</text><text x="260" y="130" text-anchor="middle">token 2</text>
<rect class="hub" x="500" y="48" width="130" height="54" rx="8"/><text class="hub" x="565" y="70" text-anchor="middle">resource</text><text class="hub" x="565" y="88" text-anchor="middle">highest token</text>
<line x1="118" y1="64" x2="200" y2="32"/><text x="140" y="40">grant</text>
<line x1="118" y1="86" x2="200" y2="118"/><text x="140" y="118">grant</text>
<line class="delay" x1="320" y1="32" x2="500" y2="64"/><text x="390" y="36">A write, delayed</text>
<line x1="320" y1="118" x2="500" y2="86"/><text x="390" y="128">B write</text>
</svg>
<ol class="phone-diagram">
<li><strong>issuer</strong> hands out token 1, then token 2.</li>
<li><strong>client A</strong> holds token 1. Its write to the resource is delayed.</li>
<li><strong>client B</strong> gets token 2 after A's lease expires, then writes.</li>
<li><strong>resource</strong> keeps the highest token and rejects older writes.</li>
</ol>
<p>A contract is the reviewed statement the Go function must satisfy. The next stages use two names. SSA is the simplified control-flow form that Go's type checker builds. IR is vergo's JSON version of that function, with types, branches, and integer widths written out. Step through the four stages vergo runs on <span class="mono">kernel.Accept</span>. Here <span class="mono">kernel</span> is the package name.</p>
<div class="pipe anchor" id="pipeline">
<a class="pipe-step {{if eq .Stage "go"}}on{{end}}" {{if eq .Stage "go"}}aria-current="true"{{end}} href="/?stage=go#pipeline"><strong>1 Go</strong><span>kernel.go</span></a>
<span class="arrow" aria-hidden="true">→</span>
<a class="pipe-step {{if eq .Stage "ssa"}}on{{end}}" {{if eq .Stage "ssa"}}aria-current="true"{{end}} href="/?stage=ssa#pipeline"><strong>2 SSA/IR</strong><span>JSON</span></a>
<span class="arrow" aria-hidden="true">→</span>
<a class="pipe-step {{if eq .Stage "lean"}}on{{end}}" {{if eq .Stage "lean"}}aria-current="true"{{end}} href="/?stage=lean#pipeline"><strong>3 Lean</strong><span>model</span></a>
<span class="arrow" aria-hidden="true">→</span>
<a class="pipe-step {{if eq .Stage "result"}}on{{end}}" {{if eq .Stage "result"}}aria-current="true"{{end}} href="/?stage=result#pipeline"><strong>4 Result</strong><span>two claims</span></a>
</div>
<div class="split">
<div class="card">
<p class="small">Selected stage: {{if eq .Stage "go"}}Go source{{else if eq .Stage "ssa"}}extracted form{{else if eq .Stage "lean"}}Lean model{{else}}result{{end}}. The panel below is the recorded output for that stage.</p>
{{if eq .Stage "go"}}
<p>You write and review ordinary Go. Accept is true when the token is nonzero and at least the resource's highest accepted token. Next advances the epoch and stays at MaxUint64 instead of wrapping to 0. Protect calls Accept before it updates the fence.</p>
<p><span class="prov"><i class="mark mark-main"></i>on main</span></p>
<figure class="code go"><figcaption><span class="lang">Go</span> · kernel.go</figcaption><pre>{{tint (index .Excerpt "accept").Text "go"}}
{{tint (index .Excerpt "next").Text "go"}}</pre></figure>
<p class="small">Protect calls <span class="mono">kernel.Accept(token, r.High)</span>.</p>
{{else if eq .Stage "ssa"}}
<p>vergo uses Go's type checker and builds SSA, the simplified control-flow form the Go compiler uses. It then lowers that to IR, vergo's JSON version of the function, so types, branches, and integer widths are explicit.</p>
<p>Look for the entry branch on token &gt; 0, and the comparison token &gt;= high.</p>
<p><span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span></p>
<details><summary>Show the recorded JSON IR</summary><figure class="code json"><figcaption><span class="lang">JSON</span> · extracted IR</figcaption><pre>{{tint .IR "json"}}</pre></figure></details>
{{else if eq .Stage "lean"}}
<p>From that IR, vergo emits a Lean program. Lean is a proof assistant, the checker for these proofs. You do not write this file. Open the model only if you want the generated text. Skip the earlier definitions: they are the shared interpreter vergo uses for every function. The Accept lines are the ones that mention token and high.</p>
<p><span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span></p>
<details><summary>Show the recorded Lean model</summary><figure class="code lean"><figcaption><span class="lang">Lean</span> · generated model</figcaption><pre>{{tint .B.Pipeline.EmitLean "lean"}}</pre></figure></details>
{{else}}
<p>vergo reports two separate checks.</p>
<p>In English: Accept(token, high) returns true if and only if token != 0 and token &gt;= high.</p>
<p class="small">The Lean below says the same thing. <span class="mono">implementation</span> is Accept translated to Lean. <span class="mono">∀ token high : Nat</span> means for every token and high. <span class="mono">Nat</span> means a natural number. <span class="mono">Prop</span> means a statement that is true or false. <span class="mono">↔</span> means if and only if.</p>
<details><summary>Show the Lean contract</summary><figure class="code lean"><figcaption><span class="lang">Lean</span> · Accept contract</figcaption><pre>{{tint .B.Proofs.AcceptContract "lean"}}</pre></figure>{{guideExplain "stop3-lean" .}}</details>
<div class="annot small">
<p><span class="status ok"><i class="ring"></i>translation_validated</span> — the generated Lean model agrees with the extracted IR on the checked interface. This checks the translation, not the contract.</p>
<p><span class="status ok"><i class="ring"></i>model_proved</span> — Lean accepted the proof and the axiom audit passed. The two checks that matter are above: the Lean model matches the extracted function, and the model satisfies the reviewed contract. The audit also lists the starting facts the proof used. Those names are propext, Classical.choice, and Quot.sound. They are Lean's usual logic rules: replacing a statement with an equivalent one, choosing a witness, and treating equal descriptions as the same value. A proof that used any other starting fact would not count.</p>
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
<p>The pipeline translates the Go your agent wrote. Next, keep the contract fixed and check the Accept edit from stop 0. <a href="/?fn=accept&amp;ver=miss#proof-controls">Open that edit in stop 3</a></p>
{{guideAsk "2" .}}
</div>
</section>

<hr class="rule">

<section id="stop-3" class="stack stop stop-3">
<div class="wrap stack">
<div class="stop-head"><span class="stop-num" aria-hidden="true">3</span><div><p class="eyebrow">Stop 3 · proofs</p>
<h2>Lock the spec, let the agent edit the Go</h2></div></div>
<p><span class="mono">model_proved</span> means Lean checked the contract for every modeled input. <span class="mono">proof_error</span> means Lean could not complete that proof. It is not a counterexample by itself. Select <strong>Missed by tests</strong>. Those edits pass go test and are proof_error on linux/amd64 and linux/386.</p>
<p>Pick Accept or Next, then Original, Planted bug, or Missed by tests.</p>
<p class="row anchor" id="proof-controls">
<a class="btn {{if eq .Fn "accept"}}{{else}}secondary{{end}}" {{if eq .Fn "accept"}}aria-current="true"{{end}} href="/?fn=accept&amp;ver={{.Ver}}#proof-controls">Accept</a>
<a class="btn {{if eq .Fn "next"}}{{else}}secondary{{end}}" {{if eq .Fn "next"}}aria-current="true"{{end}} href="/?fn=next&amp;ver={{.Ver}}#proof-controls">Next</a>
<a class="btn {{if eq .Ver "orig"}}{{else}}secondary{{end}}" {{if eq .Ver "orig"}}aria-current="true"{{end}} href="/?fn={{.Fn}}&amp;ver=orig#proof-controls">Original</a>
<a class="btn {{if eq .Ver "bug"}}{{else}}secondary{{end}}" {{if eq .Ver "bug"}}aria-current="true"{{end}} href="/?fn={{.Fn}}&amp;ver=bug#proof-controls">Planted bug</a>
<a class="btn {{if eq .Ver "miss"}}{{else}}secondary{{end}}" {{if eq .Ver "miss"}}aria-current="true"{{end}} href="/?fn={{.Fn}}&amp;ver=miss#proof-controls">Missed by tests</a>
</p>
{{if .Proof.Missed}}
<p>Showing the {{.Proof.Func}} edit the kernel tests miss. The contract is unchanged. The recorded go test run passed. The recorded status is proof_error.</p>
{{else if .Proof.Mutant}}
<p>Showing the planted {{.Proof.Func}} bug. The contract is unchanged. The recorded status is proof_error, and the recorded go test run also failed.</p>
{{else}}
<p>Showing the original {{.Proof.Func}}. The recorded status is model_proved on both platforms.</p>
{{end}}
<div class="split watch {{if ne .Ver "orig"}}is-changed{{end}}">
<div>
{{if .Proof.Missed}}<p class="note">Missed by tests: this edit was chosen to hit an input the kernel tests do not name. {{if eq .Fn "accept"}}Accept rejects the untested pair token 4, high 4.{{else}}Next returns the same epoch when the epoch is 5.{{end}} The tests check the inputs someone wrote down. The contract is checked for every modeled input.</p>
{{else if .Proof.Mutant}}<p class="note">Planted bug: {{if eq .Fn "accept"}}the comparison became token &lt;= high, so a stale token can be accepted{{else}}the MaxUint64 guard now returns epoch + 1, so Next wraps to 0{{end}}</p>{{end}}
<p class="phone-verdict">{{range .Proof.Checks}}{{if eq .Status "model_proved"}}<span class="status ok"><i class="ring"></i>model_proved</span>{{else}}<span class="status warn"><i class="ring"></i>{{.Status}}</span>{{end}}{{end}}</p>
<figure class="code go {{if ne .Ver "orig"}}is-changed{{end}}"><figcaption><span class="lang">Go</span> · kernel.go</figcaption><pre>{{.SourceHTML}}</pre></figure>
</div>
<div class="card stack">
{{if eq .Fn "accept"}}
<p>Contract in plain English: Accept(token, high) is true if and only if token != 0 and high &lt;= token.</p>
<p class="small">The Lean below says the same thing. <span class="mono">implementation</span> is Accept translated to Lean. <span class="mono">∀ token high : Nat</span> means for every token and high. <span class="mono">Nat</span> means a natural number. <span class="mono">Prop</span> means a statement that is true or false. <span class="mono">↔</span> means if and only if.</p>
<details><summary>Show the Lean contract</summary><figure class="code lean"><figcaption><span class="lang">Lean</span> · Accept contract</figcaption><pre>{{tint .B.Proofs.AcceptContract "lean"}}</pre></figure>{{guideExplain "stop3-lean" .}}</details>
{{else}}
<p>Contract in plain English: Next(epoch) returns epoch + 1 unless epoch is already MaxUint64, in which case it stays at MaxUint64 and never wraps to 0.</p>
<p class="small">The Lean below says the same thing. <span class="mono">implementation</span> is Next translated to Lean. <span class="mono">∀ epoch : Nat</span> means for every epoch. <span class="mono">Nat</span> means a natural number. <span class="mono">Prop</span> means a statement that is true or false.</p>
<details><summary>Show the Lean contract</summary><figure class="code lean"><figcaption><span class="lang">Lean</span> · Next contract</figcaption><pre>{{tint .B.Proofs.NextContract "lean"}}</pre></figure></details>
{{end}}
<p class="small">The recorded checks ran on linux/amd64 and linux/386. The functions use uint64 and bool. Each platform was checked separately.</p>
{{range .Proof.Checks}}
<p>{{.Platform}}
{{if eq .Status "model_proved"}}<span class="status ok"><i class="ring"></i>model_proved</span>
{{else}}<span class="status warn"><i class="ring"></i>{{.Status}}</span>{{end}}
<span class="prov"><i class="mark mark-rec"></i>recorded at commit {{$.CommitShort}}</span></p>
{{end}}
<p class="small"><span class="mono">model_proved</span>: Lean checked a proof that the contract holds for every modeled input. <span class="mono">proof_error</span>: Lean could not complete the proof of the unchanged contract, so the check fails. That status is not a counterexample by itself.</p>
<div class="pair">
<div>
<p>go test {{if eq .Proof.GoTest.Exit 0}}<span class="status ok"><i class="ring"></i>passed</span>{{else}}<span class="status bad"><i class="ring"></i>failed</span>{{end}}
<span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span></p>
<pre>{{tint .Proof.GoTest.Stdout "out"}}</pre>
{{guideExplain "stop3-gotest" .}}
</div>
<div>
<p>vergo verify {{if .Proof.Mutant}}<span class="status warn"><i class="ring"></i>proof_error</span>{{else}}<span class="status ok"><i class="ring"></i>model_proved</span>{{end}}
<span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span></p>
{{if .Proof.Missed}}
<p>The tests passed. The proof check failed. The tests check the inputs someone wrote down. The contract is checked for every modeled input.</p>
{{else if .Proof.Mutant}}
<p>Both checks reject this edit.</p>
{{else}}
<p>go test checks a handful of examples. model_proved covers every modeled uint64 input: all 2^128 pairs for Accept, and all 2^64 epochs for Next.</p>
{{end}}
</div>
</div>
{{if and (eq .Fn "accept") (not .Proof.Mutant)}}
<details><summary>See Lean proof for Accept</summary>
<p class="small">You review the contract. Lean checks the proof. This is the recorded proof for the original Accept.</p>
<figure class="code lean"><figcaption><span class="lang">Lean</span> · original Accept proof</figcaption><pre>{{tint .B.Proofs.AcceptProof "lean"}}</pre></figure>
</details>
{{end}}
{{if and (eq .Fn "accept") .Proof.Mutant}}
<p class="small">This Accept edit has no proof on this page. Lean returned proof_error. The original Accept proof is shown only when Original is selected.</p>
{{guideExplain "stop3-proof" .}}
{{end}}
</div>
</div>
<div class="trust-box small">
{{if .Proof.Missed}}
<p><strong>Checked:</strong> The selected missed edit passed the recorded go test run and is proof_error on linux/amd64 and linux/386. The original Accept and Next recordings are model_proved on both platforms.</p>
{{else}}
<p><strong>Checked:</strong> The original Accept and Next recordings are model_proved on linux/amd64 and linux/386. The planted bugs are proof_error on both platforms. The missed edits also pass go test and are proof_error on both platforms.</p>
{{end}}
<p><strong>Still trusted:</strong> Protect calls Accept before it updates the fence. When a packet arrives, Protect stores the new highest token in r.High. The proof of Accept does not cover that call, or packets that arrive late.</p>
</div>
<p>Both pure decisions are proved for every modeled input. That does not make the lease service safe. A proof of one function says nothing about message order, expired leases, or crashes. For that, vergo tests the real Go service against a Quint model, a short description of which events may happen in which order.</p>
{{guideAsk "3" .}}
</div>
</section>

<hr class="rule">

<section id="stop-4" class="stack stop stop-4">
<div class="wrap stack">
<div class="stop-head"><span class="stop-num" aria-hidden="true">4</span><div><p class="eyebrow">Stop 4 · messages</p>
<h2>Test the order of events across nodes</h2></div></div>
<p>Distributed bugs happen between functions: a packet sits in the network while a lease expires, a second client takes over, and the stale write arrives late. A Quint model is a short state machine of allowed events. vergo replays those events against the real Go code and stops at the first step where code and model disagree.</p>
<p>Start at step 12 to see the delayed write arrive. Client A acquires token 1 and sends a write that stalls. Two clock ticks expire A's lease. Client B acquires token 2 and writes. Then A's delayed write arrives.</p>
<p class="row anchor" id="trace-controls">
<a class="btn {{if eq .Res "orig"}}{{else}}secondary{{end}}" {{if eq .Res "orig"}}aria-current="true"{{end}} href="/?res=orig&amp;step={{.Step}}#trace-controls">Original Go resource</a>
<a class="btn {{if eq .Res "bug"}}{{else}}secondary{{end}}" {{if eq .Res "bug"}}aria-current="true"{{end}} href="/?res=bug&amp;step={{.Step}}#trace-controls">Buggy Go (Accept always true)</a>
</p>
<p class="result-line"><a href="#timeline"><span class="status {{if and (eq .Res "bug") (ge .Step 12) (not .RowsMatch)}}bad{{else}}ok{{end}}"><i class="ring"></i>{{if ge .Step 12}}{{if and (eq .Res "bug") (not .RowsMatch)}}accepted{{else}}rejected{{end}}{{else}}step {{.Step}}{{end}}</span> {{if ge .Step 12}}{{if and (eq .Res "bug") (not .RowsMatch)}}Packet 3 arrived and the buggy Go accepted it.{{else}}Packet 3 arrived and the original Go rejected it.{{end}}{{else if eq .Res "bug"}}Showing the buggy Go resource at step {{.Step}}.{{else}}Showing the original Go resource at step {{.Step}}.{{end}}</a></p>
<div class="split">
<div>
<p class="small">Real Go resource handler (Protect in lease.go) <span class="prov"><i class="mark mark-main"></i>on main</span></p>
<figure class="code go"><figcaption><span class="lang">Go</span> · lease.go</figcaption><pre>{{tint (index .Excerpt "protect").Text "go"}}</pre></figure>
<p class="small">Quint model rule (fencing.qnt) <span class="prov"><i class="mark mark-main"></i>on main</span></p>
<figure class="code quint"><figcaption><span class="lang">Quint</span> · fencing.qnt</figcaption><pre>{{tint (index .Excerpt "accepts").Text "quint"}}</pre></figure>
<p>Keep the Quint model fixed. Swap the real Go resource between the original code and a buggy copy.</p>
{{if eq .Res "bug"}}
<p>Showing the buggy Go resource at step {{.Step}}. The diagram and the comparison below are that replay.</p>
{{else}}
<p>Showing the original Go resource at step {{.Step}}. The diagram and the comparison below are that replay.</p>
{{end}}
{{if eq .Res "bug"}}
<p class="small">Recorded buggy copy used for the replay:</p>
<figure class="code go"><figcaption><span class="lang">Go</span> · recorded buggy Accept</figcaption><pre>func Accept(token, high uint64) bool {
	return true
}</pre></figure>
{{end}}
<p class="small muted">In both modes the Quint model is the unchanged specification. The same 12-step schedule is replayed against the real Go resource.</p>
</div>
<div>
<p class="row anchor" id="timeline">
{{if gt .Step 0}}<a class="btn secondary" href="/?res={{.Res}}&amp;step={{sub .Step 1}}#timeline">Previous</a>{{end}}
{{if lt .Step (sub (len .Trace.Steps) 1)}}<a class="btn secondary" href="/?res={{.Res}}&amp;step={{add .Step 1}}#timeline">Next</a>{{end}}
</p>
{{if eq .Step 12}}
<p class="small">{{if and (eq .Res "bug") (not .RowsMatch)}}Step 12: the delayed write arrived, and the buggy Go accepted it.{{else}}Step 12: the delayed write arrived, and the original Go rejected it.{{end}}</p>
{{else if lt .Step 12}}
<p class="small">Step {{.Step}}: {{stepLabel .Step}}. <a href="/?res={{.Res}}&amp;step=12#timeline">Go to step 12</a> to see whether the delayed write is accepted or rejected.</p>
{{else}}
<p class="small">Step {{.Step}}: {{stepLabel .Step}}.</p>
{{end}}
<button class="btn secondary replay" type="button" data-replay="timeline" aria-label="Replay message timeline">Replay message timeline</button>
{{.Diagram}}
<p class="phone-diagram">Step {{.Step}}: {{stepLabel .Step}}.</p>
<ol class="phone-diagram {{if ge .Step 12}}arrive-step{{end}}">
{{if ge .Step 4}}<li class="ev-packet">Packet 3 left client A at step 4{{if lt .Step 12}} and is still delayed{{end}}.</li>{{end}}
{{if ge .Step 6}}<li class="ev-lease">A's lease expired at step 6.</li>{{end}}
{{if ge .Step 11}}<li class="ev-b">B's write arrived at step 11.</li>{{end}}
{{if ge .Step 12}}<li class="ev-verdict">{{if and (eq .Res "bug") (not .RowsMatch)}}Packet 3 arrived and the buggy Go accepted it.{{else}}Packet 3 arrived and the original Go rejected it.{{end}}</li>{{end}}
</ol>
<details><summary>Text list of the same steps</summary>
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
</details>
<div class="table-scroll"><table>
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
</table></div>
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
<details class="anchor" id="recovery" {{if .ShowRecovery}}open{{end}}><summary>Resource crash and restart</summary>
<p>The recorded recovery schedule crashes and restarts the resource after token 2 is accepted. This model records the fence and each write decision. <a class="anchor-link" href="/?recovery=1&amp;step=12#recovery">Show the 8-step recovery trace</a>.</p>
{{if .ShowRecovery}}
<p class="small"><span class="prov"><i class="mark mark-rec"></i>recorded at commit {{.CommitShort}}</span> — Go matched the model in all 8 steps.</p>
<ol class="small">{{range .Recovery}}<li><span class="mono">{{.Index}}</span> {{.Label}}. Fence {{.High}}. Decisions: {{.Decisions}}.</li>{{end}}</ol>
{{end}}
</details>
{{if eq .B.WAL.Choice "wal"}}
<details class="anchor" id="wal" {{if .ShowWAL}}open{{end}}><summary>Optional: write-ahead log header</summary>
<p>This side example is not part of the lease. It checks a binary header encoder and decoder. <a class="anchor-link" href="/?wal=1&amp;step=12#wal">Show the WAL trial</a>.</p>
{{if .ShowWAL}}
<figure class="code go"><figcaption><span class="lang">Go</span> · WAL header</figcaption><pre>{{tint (index .Excerpt "wal-header").Text "go"}}</pre></figure>
<div class="table-scroll"><table>
<thead><tr><th>Rule</th><th>linux/amd64</th><th>linux/386</th><th>assumptions</th></tr></thead>
<tbody>
{{range .WALRules}}
<tr><td><span class="mono">{{.Name}}</span></td><td>{{.Amd64}}</td><td>{{.I386}}</td><td>{{len .Assumptions}}</td></tr>
{{end}}
</tbody>
</table></div>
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
<p><strong>Checked:</strong> On this replay the buggy Go disagreed with the Quint model at step 12. The original Go matched the model on the delayed-write replay{{if .ShowRecovery}} and the recovery replay shown above{{end}}.</p>
{{else}}
<p><strong>Checked:</strong> The original Go resource matched the Quint model on the recorded delayed-write replay{{if .ShowRecovery}}, and on the recovery replay shown above{{end}}.</p>
{{end}}
<p><strong>Still trusted:</strong> Model tests are not proofs. They cover only events in the model and schedules that ran. Quint uses unbounded integers. Stop 3's Lean proof covered the uint64 boundary.</p>
</div>
<p>Every proof so far was checked by Lean, a large program you install and trust. Could the check itself be a small Go program you can read?</p>
{{guideAsk "4" .}}
</div>
</section>

<hr class="rule">

<section id="stop-5" class="stack stop stop-5">
<div class="wrap stack">
<div class="stop-head"><span class="stop-num" aria-hidden="true">5</span><div><p class="eyebrow">Stop 5 · checker</p>
<h2>Recheck a proof in Go</h2></div></div>
<p>Stop 3's proofs were checked by Lean. This stop asks whether a small Go program can recheck a proof. The demo uses one arithmetic fact, Add64(x, y) - y == x, because this page does not emit certificates for Accept or Next. Lean remains the production check.</p>
<p>An obligation is the statement to be proved. A certificate is the list of proof steps for that statement. Both are stored as bytes. Native policy means this check uses the Go kernel, not Lean. At this pin, <span class="mono">vergo prove -policy native</span> checks selected scalar rules that always return. This page checks only the recorded certificate bytes against the recorded obligation bytes. It does not derive that obligation from the Go source. See <a href="https://github.com/nickethier/vergo/blob/{{.B.Commit}}/docs/commands.md">commands at the pinned commit</a>.</p>
<pre>{{tint (index .Excerpt "add64").Text "go"}}
{{tint (index .Excerpt "rule-inverse64").Text "go"}}</pre>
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
{{if .Checked}}
<div class="check-result anchor" id="checker-result" style="--result-delay: {{.ResultDelay}}">
<p>{{if .CheckOK}}<span class="status ok"><i class="ring"></i>accepted</span>{{else}}<span class="status bad"><i class="ring"></i>rejected</span>{{end}}
<span class="prov"><i class="mark mark-live"></i>checked live in this page</span></p>
<p class="mono small">{{.CheckMsg}}</p>
<p>{{.CheckExplain}}</p>
<p class="note small">A checked certificate shows the steps match the obligation, not that the obligation matches the Go source.</p>
{{if not .CheckOK}}{{guideExplain "stop5-reject" .}}{{end}}
</div>
{{end}}
<form method="post" action="/checker" class="row anchor" id="checker-controls">
<button class="btn" name="action" value="check">Check certificate</button>
<button class="btn secondary" name="action" value="damage">Damage a step</button>
<button class="btn secondary" name="action" value="restore">Restore certificate</button>
</form>
<details><summary>Malformed cases</summary>
<p class="small">Each button sends a recorded bad certificate. The names are the test-case names. In those names, hypothesis means an assumption, and refl means a step that says something equals itself.</p>
{{range .B.Checker.Malformed}}
<form method="post" action="/checker"><button class="btn secondary" name="action" value="malformed:{{.Name}}">{{.Name}}</button></form>
{{end}}
</details>
</div>
<div class="card anchor" id="checker-steps">
<p class="small">A step is one checked inference. Node numbers name expressions in the recorded obligation below. The names x and y are the two inputs of the Add64 example.</p>
{{if .Obligation}}<figure class="code json"><figcaption><span class="lang">Obligation</span> · numbered expressions</figcaption><pre>{{tint .Obligation "out"}}</pre></figure>{{end}}
{{if .Checked}}<button class="btn secondary replay" type="button" data-replay="checker" aria-label="Replay checker steps">Replay checker steps</button>{{end}}
<ol class="cert-flow {{if .Checked}}cert-walk{{end}}">
<li>Obligation: the statement to be proved.</li>
{{if .OtherGoal}}<li>This case uses a different recorded statement from the default certificate.</li>{{end}}
{{range .Steps}}
<li class="{{if and $.Checked (not $.CheckOK) (eq .Index 0) (eq $.Cert "damaged")}}damaged{{end}}">Step {{.Index}}: {{if and $.Checked (not $.CheckOK) (eq $.Cert "damaged") (eq .Index 1)}}This step still names step 0, but the checker rejected step 0, so this equality was not accepted.{{else}}{{.Words}}{{end}}{{if and $.Checked (not $.CheckOK) (eq .Index 0) (eq $.Cert "damaged")}} This damaged step is the one the checker rejected.{{end}}</li>
{{end}}
<li>Conclusion: the checker {{if not .Checked}}has not run yet{{else if .CheckOK}}accepted the certificate{{else}}rejected the certificate{{end}}.</li>
</ol>
<p><a class="bytes-link" href="/?cert={{.Cert}}&amp;bytes=1#cert-bytes">Show certificate bytes</a></p>
{{if .ShowBytes}}<p class="small anchor" id="cert-bytes">Certificate bytes</p><pre>{{.CertBytes}}</pre>{{end}}
</div>
</div>
<div class="trust-box small {{if .Checked}}check-result{{end}}" {{if .Checked}}style="--result-delay: {{.ResultDelay}}"{{end}}>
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
<summary>Native checker stages merged at the pinned commit</summary>
<p>N0 through N8 are merged at this pin. The list below is that merged status. This page vendors the certificate checker and checks one recorded scalar certificate. It does not run <span class="mono">vergo prove</span>, and it does not show that the obligation matches the Go source. Production <span class="mono">vergo verify</span> still uses Lean. Checked {{.B.NTrack.CheckedAt}}.</p>
<p class="small">In the list below, a wire format is the byte layout of a proof step. A scalar goal is a claim about plain integers or true-or-false values. A bit-vector is a fixed-width integer, the same idea as uint64. Induction means proving a loop by checking the start and then each repetition. An alias is a second name for the same storage.</p>
<ul class="list">
{{range .B.NTrack.Stages}}
<li class="card dash" style="display:block;margin:.5rem 0">
<p><strong>{{.Stage}}</strong> {{.Summary}}</p>
<p><span class="prov"><i class="mark mark-pr"></i>{{.State}}</span> <a class="tap" href="{{.URL}}">#{{.Number}}</a></p>
</li>
{{end}}
</ul>
</details>
<p>The last stop says what each verdict guarantees, what you still trust, and how to run vergo on your own module.</p>
{{guideAsk "5" .}}
</div>
</section>

<hr class="rule">

<section id="stop-6" class="stack stop stop-6">
<div class="wrap stack">
<div class="stop-head"><span class="stop-num" aria-hidden="true">6</span><div><p class="eyebrow">Stop 6 · try it</p>
<h2>What to run on Monday</h2></div></div>
<p>Run the everyday commands from your module root. The connect example below uses a model file in the Vergo repository, so run that command from the repository root.</p>
<div class="try">
<div class="card"><h3>1. Start with Go only</h3>
<pre>go install github.com/nickethier/vergo/cmd/vergo@latest
vergo scan</pre>
<pre>vergo try</pre>
<p class="small">Needs Go 1.26+. This install line installs v0.5.0. vergo scan suggests starter rules. Copy a suggested rule into a _test.go file, review it, then run vergo try. vergo try prints passed or broken for each rule, without Lean. Stop 1 shows a recorded broken vergo try result and, after you pick Fixed return, a recorded proved vergo verify result.</p></div>
<div class="card"><h3>2. Add Lean and the agent skill</h3>
<pre>vergo setup
vergo verify ./...</pre>
<p class="small">vergo setup installs Lean 4.22.0 and writes a coding-agent skill into the module. It asks for confirmation before it installs anything. Run it again with -yes to go ahead. vergo verify prints proved, broken, unproved, or blocked for each rule. These commands work with the v0.5.0 install above.</p></div>
<div class="card"><h3>3. Add a Quint model for events</h3>
<pre>vergo setup -quint
vergo connect -spec examples/distributed/fenced/verify/fenced.qnt -invariant safe
vergo verify</pre>
<p class="small">These commands work with the v0.5.0 install. The connect command was run from the Vergo repository root, where that model file exists. You or your coding agent describe message order, timers, or crashes in Quint. The <a href="https://github.com/nickethier/vergo/blob/{{.B.Commit}}/examples/distributed/fenced/verify/fenced.qnt">fenced lease model</a> is one starting point. The name safe is the condition that must hold in every state. vergo connect writes the Go test that replays runs against your code. You fill in each TODO: start your service in Reset, call your code from each action, and read the state back in Snapshot. The test imports a Vergo package, so this adds Vergo to your go.mod.</p></div>
</div>
<div class="card">
<h3>Prompt for your coding agent</h3>
<pre class="prose">Read the Vergo skill if it is in this module. Pick one function where a mistake would be expensive, such as a limit, a permission, a price or a state change. Write a RuleXxx function in a _test.go file that says what must be true. Run vergo try. If it finds a failing input, show me the input and say whether the code or the rule is wrong. Do not weaken the rule to make the check pass. If Lean is installed, run vergo verify ./... and report proved, broken, unproved or blocked for each rule.</pre>
</div>
<h3>What a verdict means</h3>
<div class="table-scroll verdicts"><table>
<thead><tr><th>Verdict</th><th>Meaning</th><th>Example from this tour</th></tr></thead>
<tbody>
<tr><td><span class="status ok"><i class="ring"></i>proved</span></td><td>Lean checked a proof that the rule holds for every modeled input.</td><td>Fixed CanRefund. The WAL header rules are proved under the listed assumptions.</td></tr>
<tr><td><span class="status bad"><i class="ring"></i>broken</span></td><td>vergo found a concrete input that breaks the rule.</td><td>Wrapping CanRefund: paid=1, refunded=1, amount=MaxUint64.</td></tr>
<tr><td><span class="status gray"><i class="ring"></i>unproved</span></td><td>vergo found neither a proof nor a failing input.</td><td>None of the recorded tour runs ended unproved.</td></tr>
<tr><td><span class="status gray"><i class="ring"></i>blocked</span></td><td>vergo cannot model the code the rule calls. vergo try can still test the rule.</td><td>None of the recorded tour runs were blocked.</td></tr>
<tr><td><span class="status ok"><i class="ring"></i>model_proved</span></td><td>Lean checked the contract against the generated model, and the axiom audit passed.</td><td>Original Accept and Next in stop 3.</td></tr>
<tr><td><span class="status warn"><i class="ring"></i>proof_error</span></td><td>Lean could not complete the proof of the unchanged contract. This is not a counterexample by itself.</td><td>The planted bugs, and the edits the kernel tests miss, in stop 3.</td></tr>
<tr><td><span class="status ok"><i class="ring"></i>translation_validated</span></td><td>The generated Lean model agrees with the extracted IR. This does not prove the contract.</td><td>The original Accept and Next recordings.</td></tr>
</tbody>
</table></div>
<p>A Quint model test runs real Go code against event sequences from the model. A pass covers the runs that were tried. It is not a proof.</p>
<ul class="bullets">
<li>You still trust vergo's translation, the reviewed rule, contract, or model, Lean's pinned toolchain, and for models Quint plus the simulated clock and network.</li>
<li>An Assumes: line in a verify report names a library call or model limit that vergo did not prove and instead assumed. The WAL panel lists the recorded assumptions for that example.</li>
<li>Outside a rule proof: concurrency, databases, package initialization with side effects, reflection, unsafe, and the compiled binary.</li>
</ul>
<div class="card"><h3>Commands that need a build from the pinned commit</h3>
<pre>git clone https://github.com/nickethier/vergo
cd vergo
git checkout {{.B.Commit}}
go build -o ./vergo ./cmd/vergo
./vergo prove -policy native -run '^RuleInverse64$' ./internal/proofbench/testdata/scalar
./vergo verify --contracts ./internal/modcontract/testdata/quota</pre>
<p class="small">Published v0.5.0 is older than the pinned code. It has no prove command and no --contracts flag. go install of the pinned commit failed here: the published pkg v0.5.0 lacks code that commit needs, including quint.GointVersion. The clone uses the repository's go.work file. These two commands were run from that checkout.</p></div>
<p><a class="tap" href="https://github.com/nickethier/vergo/blob/{{.B.Commit}}/docs/guarantees.md">Full guarantees at the pinned commit</a></p>
<details>
<summary>Modular contracts merged at the pinned commit</summary>
<p>MC0 through MC10 are merged at this pin. A modular contract is a function in a test file whose name begins with Contract, such as ContractQuotaBalance, written with pkg/contract. <span class="mono">vergo verify --contracts</span> checks the quota fixture in the Vergo repository. That command is experimental and does not write a saved production result. The fenced lease example still uses Lean contracts. See <a href="https://github.com/nickethier/vergo/blob/{{.B.Commit}}/docs/modular-contracts.md">modular contracts at the pinned commit</a>. Still unproven here: production use, general mutable state, and any claim about the compiled binary.</p>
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
{{guideAsk "6" .}}
</div>
</section>
</main>
<script>
(() => {
  const root = document.documentElement;
  root.classList.add('js');
  const bar = document.querySelector('.stops .wrap');
  const links = new Map([...document.querySelectorAll('.stops a')].map(a => [a.getAttribute('href').slice(1), a]));
  const show = a => {
    if (!a || !bar) return;
    const left = a.offsetLeft, right = left + a.offsetWidth;
    if (left < bar.scrollLeft) bar.scrollLeft = left - 8;
    else if (right > bar.scrollLeft + bar.clientWidth) bar.scrollLeft = right - bar.clientWidth + 8;
  };
  const mark = () => {
    const sections = [...document.querySelectorAll('section[id]')];
    let current = sections[0];
    for (const section of sections) {
      if (section.getBoundingClientRect().top <= 96) current = section;
    }
    links.forEach(a => a.removeAttribute('aria-current'));
    const a = current && links.get(current.id);
    a?.setAttribute('aria-current', 'true');
    show(a);
  };
  mark();
  addEventListener('scroll', mark, { passive: true });
  document.querySelectorAll('.stops a').forEach(a => a.addEventListener('click', () => root.classList.add('smooth')));
  if (matchMedia('(prefers-reduced-motion: reduce)').matches) return;
  const start = el => { el.classList.remove('seen'); el.getBoundingClientRect(); el.classList.add('seen'); };
  const groups = [...document.querySelectorAll('.watch, .seq, .cert-walk, .phone-diagram.arrive-step, .lease-trace')];
  const play = new IntersectionObserver(es => {
    for (const e of es) if (e.isIntersecting && e.intersectionRatio >= 0.33) {
      start(e.target);
      if (e.target.classList.contains('cert-walk')) document.querySelectorAll('.check-result').forEach(start);
      play.unobserve(e.target);
    }
  }, { threshold: 0.33 });
  groups.forEach(el => play.observe(el));
  document.querySelectorAll('[data-replay]').forEach(btn => btn.addEventListener('click', () => {
    if (btn.dataset.replay === 'timeline') document.querySelectorAll('.seq, .phone-diagram.arrive-step').forEach(start);
    else if (btn.dataset.replay === 'lease') document.querySelectorAll('.lease-trace').forEach(start);
    else {
      const walk = document.querySelector('.cert-walk');
      const results = [...document.querySelectorAll('.check-result')];
      results.forEach(el => { el.classList.remove('seen'); el.classList.add('hold'); });
      if (walk) start(walk);
      const wait = walk ? (walk.querySelectorAll('li').length * 300 + 300) : 0;
      setTimeout(() => results.forEach(el => { el.style.setProperty('--result-delay', '0s'); el.classList.remove('hold'); start(el); }), wait);
    }
  }));
})();
</script>
</body></html>`
