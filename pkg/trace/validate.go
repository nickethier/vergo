package trace

import (
	"bytes"
	"context"
	_ "embed"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"
	"time"

	"github.com/nickethier/vergo/pkg/internal/conformance"
	"github.com/nickethier/vergo/pkg/internal/quint"
)

//go:embed engine.qnt
var engineSource string

// Report statuses.
const (
	StatusPassed       = "conformance_passed"
	StatusRefuted      = "refuted"
	StatusError        = "error"
	StatusInconclusive = "inconclusive"
)

// Trace evidence distinguishes a search over admissible orderings from
// checking a single causal merge.
const (
	MethodLinearizability  = "linearizability"
	MethodCausalMonitor    = "causal_monitor"
	MethodCausalExhaustive = "causal_exhaustive"
)

const (
	defaultMaxOverlap = 12
	checkModule       = "vergo_trace_check"
	maxDiagnosedOps   = 12
	quintTimeout      = conformance.TraceTimeoutSeconds * time.Second
)

// Config selects the protocol to validate a trace against.
//
// The Spec module must expose State, Event, initial and
// transition(s: State, ev: Event): Set[State], and should be pure (no vars).
// The generated check module reserves the names configs, segment, linearized,
// alive, traceOp, TraceOp and seg_N.
type Config struct {
	// Spec is the path to the Quint protocol file.
	Spec string
	// Module is the module to import from Spec. Defaults to the base file name
	// without ".qnt".
	Module string
	// MaxOverlap caps how many calls may be in flight at once in any segment.
	// Linearization search is exponential in overlap, so larger traces fail
	// closed instead. Defaults to 12.
	MaxOverlap int
	// AllowEmpty accepts a trace with no operations. By default it is an error,
	// since an empty trace usually means the instrumentation recorded nothing.
	AllowEmpty bool
}

// Report is the outcome of validating one trace.
type Report struct {
	Status string
	Method string
	Module string
	Nodes  int // distinct process identities observed by a causal monitor
	// Orders counts complete orders checked, including a refuted order.
	Orders, MaxOrders  int
	Exhausted          bool       // every legal order checked, set only for universal success
	CausalSHA256       string     // digest of declared graph, payloads and exploration mode
	Witness            []EventRef // shortest unsafe prefix of the first failing order checked
	Spec               string
	SpecSHA256         string
	QuintVersion       string
	Ops                int
	Segments           int
	MaxObservedOverlap int
	// FailingSegment is the zero-based segment with no accepted linearization
	// (zero on a causal monitor violation),
	// or -1 when the trace passed or could not be checked.
	FailingSegment int
	Diagnosis      string
	Duration       time.Duration

	failure  *conformance.Failure
	timeline []conformance.TimelineStep
}

// segmentOps orders ops by (Invoke, Return, ID) and cuts them at quiescent
// points, where every earlier op has returned before the next one is invoked.
// Linearization order across such a cut is forced, so each segment can be
// searched independently from the states the previous one reached. It also
// returns the largest number of calls in flight at once in any segment; ops
// that share an interval belong to one call.
func segmentOps(ops []Op) ([][]Op, int) {
	sorted := slices.Clone(ops)
	slices.SortFunc(sorted, func(a, b Op) int {
		switch {
		case a.Invoke != b.Invoke:
			return cmpInt64(a.Invoke, b.Invoke)
		case a.Return != b.Return:
			return cmpInt64(a.Return, b.Return)
		}
		return a.ID - b.ID
	})
	var segments [][]Op
	var cur []Op
	var maxReturn int64
	for _, op := range sorted {
		if len(cur) > 0 && maxReturn < op.Invoke {
			segments = append(segments, cur)
			cur = nil
		}
		cur = append(cur, op)
		maxReturn = max(maxReturn, op.Return)
	}
	if len(cur) > 0 {
		segments = append(segments, cur)
	}
	overlap := 0
	for _, seg := range segments {
		overlap = max(overlap, segmentOverlap(seg))
	}
	return segments, overlap
}

func cmpInt64(a, b int64) int {
	switch {
	case a < b:
		return -1
	case a > b:
		return 1
	}
	return 0
}

// segmentOverlap returns the maximum number of distinct calls in flight.
func segmentOverlap(seg []Op) int {
	type edge struct {
		stamp int64
		delta int
	}
	type interval struct{ invoke, ret int64 }
	seen := make(map[interval]bool, len(seg))
	var edges []edge
	for _, op := range seg {
		iv := interval{op.Invoke, op.Return}
		if seen[iv] {
			continue
		}
		seen[iv] = true
		edges = append(edges, edge{op.Invoke, 1}, edge{op.Return, -1})
	}
	// Ties are impossible for recorder stamps; order returns first if forged.
	slices.SortFunc(edges, func(a, b edge) int {
		if a.stamp != b.stamp {
			return cmpInt64(a.stamp, b.stamp)
		}
		return a.delta - b.delta
	})
	cur, peak := 0, 0
	for _, e := range edges {
		cur += e.delta
		peak = max(peak, cur)
	}
	return peak
}

func checkOps(ops []Op) error {
	ids := make(map[int]bool, len(ops))
	for _, op := range ops {
		if op.Invoke >= op.Return {
			return fmt.Errorf("op %d: invoke stamp %d is not before return stamp %d", op.ID, op.Invoke, op.Return)
		}
		if ids[op.ID] {
			return fmt.Errorf("duplicate op id %d", op.ID)
		}
		ids[op.ID] = true
	}
	return nil
}

func newReport(method, spec, module string) Report {
	if module == "" {
		module = strings.TrimSuffix(filepath.Base(spec), ".qnt")
	}
	return Report{Status: StatusError, Method: method, Spec: spec, Module: module, FailingSegment: -1}
}

// Execute validates the recorded trace against cfg.Spec using Quint. It never
// fails or skips t; a refuted trace is reported as Status "refuted" with a nil
// error, and anything that prevents a verdict returns Status "error" and an
// error.
func Execute(t *testing.T, rec *Recorder, cfg Config) (Report, error) {
	t.Helper()
	runner, err := quint.Resolve()
	if err != nil {
		return newReport(MethodLinearizability, cfg.Spec, cfg.Module), err
	}
	return execute(t, runner, rec, cfg)
}

func execute(t *testing.T, runner *quint.Runner, rec *Recorder, cfg Config) (report Report, err error) {
	t.Helper()
	start := time.Now()
	report = newReport(MethodLinearizability, cfg.Spec, cfg.Module)
	defer func() {
		report.Duration = time.Since(start)
		if err != nil {
			report.Status = StatusError
		}
	}()

	if !strings.HasSuffix(cfg.Spec, ".qnt") {
		return report, errors.New("trace: Config.Spec must name a .qnt file")
	}
	if !identRe.MatchString(report.Module) {
		return report, fmt.Errorf("trace: invalid Quint module name %q", report.Module)
	}
	maxOverlap := cfg.MaxOverlap
	if maxOverlap <= 0 {
		maxOverlap = defaultMaxOverlap
	}

	if open := rec.Open(); open > 0 {
		return report, fmt.Errorf("trace: %d unfinished Begin call(s) were never ended; use Watchdog for potentially hanging calls", open)
	}
	ops := rec.Ops()
	report.Ops = len(ops)
	if len(ops) == 0 && !cfg.AllowEmpty {
		return report, errors.New("trace: empty trace (nothing was recorded); set Config.AllowEmpty to accept")
	}
	if err := checkOps(ops); err != nil {
		return report, fmt.Errorf("trace: %w", err)
	}
	segments, overlap := segmentOps(ops)
	report.Segments, report.MaxObservedOverlap = len(segments), overlap
	if overlap > maxOverlap {
		return report, fmt.Errorf("trace: %d calls overlap in one segment, above MaxOverlap %d; "+
			"linearization search is exponential in overlap, so reduce concurrency or raise Config.MaxOverlap", overlap, maxOverlap)
	}

	hashBefore, _, err := quint.SpecClosureSHA256(cfg.Spec)
	if err != nil {
		return report, fmt.Errorf("trace: hash spec: %w", err)
	}
	report.SpecSHA256 = hashBefore
	ctx, cancel := context.WithTimeout(t.Context(), quintTimeout)
	defer cancel()
	if report.QuintVersion, err = runner.Version(ctx); err != nil {
		return report, err
	}

	if len(ops) == 0 {
		report.Status = StatusPassed
		return report, nil
	}

	specAbs, err := filepath.Abs(cfg.Spec)
	if err != nil {
		return report, err
	}
	dir := t.TempDir()
	source, rendered, err := generateCheck(dir, specAbs, report.Module, segments)
	if err != nil {
		return report, err
	}
	if err := os.WriteFile(filepath.Join(dir, "engine.qnt"), []byte(engineSource), 0o600); err != nil {
		return report, err
	}
	sim, err := runCheck(ctx, runner, dir, source, len(ops)+2, report)
	if err != nil {
		return report, err
	}
	if sim.Status != "refuted" {
		if err := checkCompletion(sim, report.Ops, report.Segments); err != nil {
			return report, fmt.Errorf("trace: %s linearizability check incomplete: %w", report.Module, err)
		}
		report.Status = StatusPassed
		return report, nil
	}
	failing, linearized, frontier, err := parseFailure(sim.RawJSON)
	if err != nil {
		return report, fmt.Errorf("trace: refuted but counterexample unreadable: %w", err)
	}
	if failing < 0 || failing >= len(segments) {
		return report, fmt.Errorf("trace: counterexample names segment %d of %d", failing, len(segments))
	}
	report.Status = StatusRefuted
	report.FailingSegment = failing
	report.Diagnosis = diagnose(failing, len(segments), segments[failing], rendered, linearized, frontier)
	report.failure = explainOrder(sim.Failure, segments, failing, rendered, linearized)
	return report, nil
}

// runCheck runs a deterministic check and binds it to the same spec closure
// as the one hashed before invoking Quint.
func runCheck(ctx context.Context, runner *quint.Runner, dir, source string, steps int, report Report) (*quint.SimResult, error) {
	checkPath := filepath.Join(dir, "check.qnt")
	if err := os.WriteFile(checkPath, []byte(source), 0o600); err != nil {
		return nil, err
	}

	sim, err := runner.Simulate(ctx, quint.SimOpts{
		Spec: checkPath, Main: checkModule, Invariant: "alive", Samples: 1, MaxSteps: steps,
	})
	if err != nil {
		return nil, explainModelErrors(err, source, report)
	}

	hashAfter, _, err := quint.SpecClosureSHA256(report.Spec)
	if err != nil {
		return nil, fmt.Errorf("trace: re-hash spec: %w", err)
	}
	if hashAfter != report.SpecSHA256 {
		return nil, errors.New("trace: spec files changed while validating")
	}

	return sim, nil
}

// generateCheck builds the Quint module that searches for a linearization of
// each segment in turn. Segments are separate small definitions, since Quint's
// typechecker slows sharply on one very large literal.
func generateCheck(dir, specAbs, module string, segments [][]Op) (source string, rendered map[int]string, err error) {
	rel, err := filepath.Rel(dir, strings.TrimSuffix(specAbs, ".qnt"))
	if err != nil {
		return "", nil, fmt.Errorf("trace: locate spec from %s: %w", dir, err)
	}
	rendered = make(map[int]string)
	var b strings.Builder
	fmt.Fprintf(&b, "module %s {\n", checkModule)
	fmt.Fprintf(&b, "  import %s.* from %q\n", module, filepath.ToSlash(rel))
	b.WriteString("  import vergo_trace_engine as E from \"./engine\"\n")
	b.WriteString("  type TraceOp = E::Op[Event]\n")
	b.WriteString("  pure def traceOp(id: int, invoke: int, ret: int, ev: Event): TraceOp = { id: id, invoke: invoke, ret: ret, ev: ev }\n")
	names := make([]string, len(segments))
	for i, seg := range segments {
		names[i] = "seg_" + strconv.Itoa(i)
		items := make([]string, len(seg))
		for j, op := range seg {
			ev, err := Q(op.Event)
			if err != nil {
				return "", nil, fmt.Errorf("trace: op %d: %w", op.ID, err)
			}
			rendered[op.ID] = ev
			items[j] = fmt.Sprintf("traceOp(%d, %d, %d, %s)", op.ID, op.Invoke, op.Return, ev)
		}
		fmt.Fprintf(&b, "  pure val %s: Set[TraceOp] = Set(%s)\n", names[i], eventLines(items))
	}
	fmt.Fprintf(&b, "  pure val segments: List[Set[TraceOp]] = [%s]\n", strings.Join(names, ", "))
	b.WriteString(`
  var configs: Set[E::Config[State]]
  var segment: int
  var linearized: int

  action init = all {
    configs' = Set({ st: initial, done: Set() }),
    segment' = 0,
    linearized' = 0,
  }

  // Each step linearizes one more op of the current segment in every
  // configuration. Finishing a segment keeps only the reached states.
  action step = {
    val ops = segments[segment]
    val advanced = E::advance(configs, ops, transition)
    val finished = advanced.size() > 0 and linearized + 1 == ops.size()
    all {
      segment < segments.length(),
      configs' = if (finished) E::collapse(advanced) else advanced,
      segment' = if (finished) segment + 1 else segment,
      linearized' = if (finished) 0 else linearized + 1,
    }
  }

  val alive = configs.size() > 0
}
`)
	return b.String(), rendered, nil
}

// irNode is the part of Quint's IR JSON needed to verify a trace verdict.
type irNode struct {
	Opcode string          `json:"opcode"`
	Kind   string          `json:"kind"`
	Value  json.RawMessage `json:"value"`
	Args   []irNode        `json:"args"`
}

// A successful simulation can stop at a disabled action. Require the initial
// state and one step per operation, with a surviving configuration after
// collapsing the final segment. Decode only the final search frontier.
func checkCompletion(sim *quint.SimResult, ops, segments int) error {
	if sim.Status != "simulated" {
		return fmt.Errorf("unexpected simulation status %q", sim.Status)
	}
	var res struct {
		Trace []json.RawMessage `json:"trace"`
	}
	if err := json.Unmarshal(sim.RawJSON, &res); err != nil {
		return err
	}
	if len(res.Trace) != ops+1 {
		return fmt.Errorf("got %d states, expected an initial state and %d operation steps", len(res.Trace), ops)
	}
	var last irNode
	if err := json.Unmarshal(res.Trace[ops], &last); err != nil {
		return err
	}
	vars := stateVars(last)
	if len(vars) != 3 {
		return errors.New("missing or ambiguous final state")
	}
	segment, err := intVar(vars, "segment")
	if err != nil {
		return err
	}
	linearized, err := intVar(vars, "linearized")
	if err != nil {
		return err
	}
	if segment != segments || linearized != 0 {
		return fmt.Errorf("finished %d of %d segments with %d partial steps", segment, segments, linearized)
	}
	configs := vars["configs"]
	if configs.Kind != "app" || configs.Opcode != "Set" || len(configs.Args) == 0 {
		return errors.New("missing or empty final configuration set")
	}
	for _, config := range configs.Args {
		fields := stateVars(config)
		done := fields["done"]
		if len(fields) != 2 || fields["st"].Kind == "" || done.Kind != "app" || done.Opcode != "Set" || done.Args == nil || len(done.Args) != 0 {
			return errors.New("malformed or uncollapsed final configuration")
		}
	}
	return nil
}

// parseFailure reads the failing segment, the number of ops linearized in it
// before every configuration died, and the live configuration count just
// before that, from a violated simulation's counterexample.
func parseFailure(raw []byte) (segment, linearized, frontier int, err error) {
	var res struct {
		Trace []irNode `json:"trace"`
	}
	dec := json.NewDecoder(bytes.NewReader(raw))
	if err := dec.Decode(&res); err != nil {
		return 0, 0, 0, err
	}
	if len(res.Trace) < 2 {
		return 0, 0, 0, fmt.Errorf("counterexample has %d states", len(res.Trace))
	}
	last, prev := stateVars(res.Trace[len(res.Trace)-1]), stateVars(res.Trace[len(res.Trace)-2])
	if segment, err = intVar(last, "segment"); err != nil {
		return 0, 0, 0, err
	}
	if linearized, err = intVar(last, "linearized"); err != nil {
		return 0, 0, 0, err
	}
	configs, ok := prev["configs"]
	if !ok {
		return 0, 0, 0, errors.New("counterexample lacks configs")
	}
	return segment, linearized - 1, len(configs.Args), nil
}

// stateVars maps variable names to values in a Rec node whose args alternate
// name, value. Invalid records cannot supply evidence.
func stateVars(state irNode) map[string]irNode {
	if state.Kind != "app" || state.Opcode != "Rec" || len(state.Args)%2 != 0 {
		return nil
	}
	vars := make(map[string]irNode)
	for i := 0; i < len(state.Args); i += 2 {
		var name string
		if state.Args[i].Kind != "str" || json.Unmarshal(state.Args[i].Value, &name) != nil {
			return nil
		}
		if _, duplicate := vars[name]; duplicate {
			return nil
		}
		vars[name] = state.Args[i+1]
	}
	return vars
}

func intVar(vars map[string]irNode, name string) (int, error) {
	node, ok := vars[name]
	if !ok || node.Kind != "int" {
		return 0, fmt.Errorf("Quint state lacks int variable %s", name)
	}
	n, err := strconv.Atoi(strings.Trim(string(node.Value), `"`))
	if err != nil {
		return 0, fmt.Errorf("Quint state variable %s: %w", name, err)
	}
	return n, nil
}

func diagnose(index, total int, seg []Op, rendered map[int]string, linearized, frontier int) string {
	var b strings.Builder
	fmt.Fprintf(&b, "segment %d of %d has no accepted linearization. After %d of %d operations, "+
		"none of the %d surviving configurations could accept a next operation. Operations (id [invoke,return] event):",
		index+1, total, linearized, len(seg), frontier)
	for i, op := range seg {
		if i == maxDiagnosedOps {
			fmt.Fprintf(&b, "\n  ... and %d more", len(seg)-i)
			break
		}
		fmt.Fprintf(&b, "\n  %d [%d,%d] %s", op.ID, op.Invoke, op.Return, rendered[op.ID])
	}
	return b.String()
}

// Validate checks the recorded trace against cfg and fails t unless it is
// linearizable under the protocol. It skips t when Quint is not installed,
// unless VERGO_REQUIRE_QUINT=1 (or VERGO_QUINT_BIN is set), and writes a
// conformance artifact when VERGO_CONFORMANCE_ARTIFACT_DIR is set.
func Validate(t *testing.T, rec *Recorder, cfg Config) Report {
	t.Helper()
	report, err := execute(t, requireRunner(t), rec, cfg)
	return finishValidation(t, report, err, nil)
}

func requireRunner(t testing.TB) *quint.Runner {
	t.Helper()
	runner, err := quint.Resolve()
	if err != nil {
		if os.Getenv("VERGO_REQUIRE_QUINT") == "1" || os.Getenv("VERGO_QUINT_BIN") != "" || !errors.Is(err, exec.ErrNotFound) {
			t.Fatalf("trace: Quint unavailable: %v", err)
		}
		t.Skipf("trace: Quint unavailable: %v", err)
	}
	return runner
}

func finishValidation(t *testing.T, report Report, err error, files map[string]string) Report {
	t.Helper()
	switch {
	case err != nil:
		report.failure = &conformance.Failure{Kind: conformance.FailSetup, Message: strings.TrimPrefix(err.Error(), "trace: ")}
	case report.Status == StatusPassed:
	case report.failure == nil:
		report.failure = &conformance.Failure{Kind: conformance.FailBudget, Message: report.Diagnosis}
	}
	emitArtifact(t, report, err, files)
	if f := report.failure; f != nil {
		if os.Getenv(conformance.EnvArtifactDir) != "" {
			t.Fatal(conformance.Recorded)
		}
		t.Fatalf("%s\n\n%s\n\nNext: %s", f.Headline(), f.Text(report.timeline), f.Next())
	}
	return report
}

// emitArtifact records the outcome for vergo verify when
// VERGO_CONFORMANCE_ARTIFACT_DIR is set.
func emitArtifact(t *testing.T, report Report, runErr error, files map[string]string) {
	t.Helper()
	artifact := conformance.Artifact{
		Kind:         "trace",
		Method:       report.Method,
		Module:       report.Module,
		Nodes:        report.Nodes,
		Orders:       report.Orders,
		MaxOrders:    report.MaxOrders,
		Exhausted:    report.Exhausted,
		CausalSHA256: report.CausalSHA256,
		MaxOverlap:   report.MaxObservedOverlap,
		Test:         t.Name(),
		Status:       report.Status,
		Spec:         report.Spec,
		SpecSHA256:   report.SpecSHA256,
		TraceFiles:   files,
		QuintVersion: report.QuintVersion,
		Ops:          report.Ops,
		Segments:     report.Segments,
		DurationMS:   report.Duration.Milliseconds(),
		Error:        report.Diagnosis,
		Failure:      report.failure,
		Timeline:     report.timeline,
	}
	if report.Method == MethodCausalExhaustive {
		limits := conformance.ExhaustiveLimits()
		artifact.CausalLimits = &limits
	}
	for _, ref := range report.Witness {
		artifact.Witness = append(artifact.Witness, conformance.EventRef(ref))
	}
	if runErr != nil {
		artifact.Error = runErr.Error()
	}
	if err := conformance.Emit(artifact); err != nil {
		t.Errorf("trace: emit conformance artifact: %v", err)
	}
}
