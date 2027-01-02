package quint

import (
	"cmp"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"maps"
	"math/rand/v2"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"time"

	"github.com/nickethier/goint"
)

// GointVersion is the version of the module that pkg/go.mod requires. Another
// version can take other random runs for a seed.
const GointVersion = "v0.0.0-20270101222829-d373cc0e734c"

// The engines that can check every run of a model up to a bound.
const (
	BackendGoint    = "goint"
	BackendApalache = "apalache"
)

// BoundedChecker checks every run of a model up to a bound. Goint does it by
// visiting each state, and Runner by asking Apalache.
type BoundedChecker interface {
	VerifyBMC(context.Context, BMCOpts) (*BMCResult, error)
	CheckBMCObservation(context.Context, BMCOpts, string) (*BMCObservationResult, error)
}

// Goint runs models with the goint that is built into Vergo. It needs no other
// program.
type Goint struct{}

const (
	// A bounded check stops here instead of using up the memory.
	maxCheckHeap = 4 << 30
	useApalache  = "use Apalache, which needs Quint and Java 21 and does not visit each state. Set bmc_backend: apalache in vergo.yaml, or pass -backend apalache to vergo model verify"
)

// Typecheck checks all modules that spec needs.
func (Goint) Typecheck(ctx context.Context, spec string) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	spec, err := specPath(spec)
	if err != nil {
		return err
	}
	return modelErrors(goint.Typecheck(goint.Spec{File: spec, ReadFile: reader(spec)}))
}

// reader reads the files of a spec as Quint does, and as SpecClosureSHA256
// expects: imported files get LF line ends, and the spec itself stays as it is.
func reader(spec string) func(string) ([]byte, error) {
	return func(path string) ([]byte, error) {
		data, err := os.ReadFile(path)
		if err == nil && filepath.Clean(path) != spec {
			data = withLF(data)
		}
		return data, err
	}
}

// model is a loaded model and the names that its traces use.
type model struct {
	*goint.Model
	file    string
	outline *goint.Outline
	vars    map[string]string // From the names in goint to those in traces.
	picks   []string
}

func load(ctx context.Context, spec goint.Spec) (*model, error) {
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	var err error
	if spec.File, err = specPath(spec.File); err != nil {
		return nil, err
	}
	spec.ReadFile = reader(spec.File)
	loaded, err := goint.Load(spec)
	if err != nil {
		return nil, loadErrors(err, spec)
	}
	outline, err := loaded.Outline()
	if err != nil {
		return nil, modelErrors(err)
	}
	m := &model{Model: loaded, file: spec.File, outline: outline, vars: map[string]string{}}
	// A short name is enough unless two modules have the same one.
	count := map[string]int{}
	for _, v := range outline.Vars {
		count[ShortName(v.Name)]++
	}
	for _, v := range outline.Vars {
		m.vars[v.Name] = v.Name
		if short := ShortName(v.Name); count[short] == 1 {
			m.vars[v.Name] = short
		}
	}
	picks := map[string]bool{}
	for _, a := range outline.Actions {
		for _, p := range a.Picks {
			picks[p.Name] = true
		}
	}
	m.picks = slices.Sorted(maps.Keys(picks))
	return m, nil
}

// loadErrors explains the mistakes in what a caller asks for, which are at no
// place in the model. The others are in the model.
func loadErrors(err error, spec goint.Spec) error {
	var list goint.Mistakes
	if !errors.As(err, &list) {
		return err
	}
	var missing []string
	for _, m := range list {
		quoted, ok := strings.CutPrefix(m.Pos.File, "<expression ")
		name, e := strconv.Unquote(strings.TrimSuffix(quoted, ">"))
		if !ok || e != nil {
			continue
		}
		absent := m.Code == "QNT404" && strings.Contains(m.Message, "'"+name+"'")
		switch isAction := name == "init" || name == "step"; {
		case isAction && absent:
			missing = append(missing, name)
		case isAction:
			return fmt.Errorf("%s has a mistake: %s", name, m.Message)
		case absent && slices.Contains(spec.Invariants, name):
			return &MissingInvariant{name}
		case absent:
			return fmt.Errorf("the model has no definition named %s", name)
		case strings.Contains(m.Message, "must have the type bool"):
			return fmt.Errorf("%s must be true or false in every state: %s", name, m.Message)
		default:
			return fmt.Errorf("%s: %s", name, m.Message)
		}
	}
	if len(missing) > 0 {
		return fmt.Errorf("the model needs an action named %s", strings.Join(missing, " and one named "))
	}
	return modelErrors(err)
}

// itf writes a trace in the format of quint run --out-itf. With steps, it also
// has the action and the picks that led to each state, as with --mbt.
func (m *model) itf(status string, t *goint.Trace, steps bool) (json.RawMessage, error) {
	const taken, picked = "mbt::actionTaken", "mbt::nondetPicks"
	vars := slices.Sorted(maps.Values(m.vars))
	if steps {
		vars = append(vars, taken, picked)
	}
	states := make([]map[string]any, len(t.States))
	for i, s := range t.States {
		state := map[string]any{"#meta": map[string]int{"index": i}}
		states[i] = state
		for from, to := range m.vars {
			v, err := s.Value(from)
			if err != nil {
				return nil, fmt.Errorf("write a trace: %s: %w", to, err)
			}
			if v != nil {
				state[to] = v
			}
		}
		if !steps {
			continue
		}
		picks := map[string]any{}
		for _, name := range m.picks {
			picks[name] = map[string]any{"tag": "None", "value": map[string]any{"#tup": []any{}}}
		}
		for _, p := range t.Steps[i].Picks {
			v, err := p.Value()
			if err != nil {
				return nil, fmt.Errorf("write a trace: %s: %w", p.Name, err)
			}
			picks[p.Name] = map[string]any{"tag": "Some", "value": v}
		}
		state[taken], state[picked] = actionName(t.Steps[i], i == 0), picks
	}
	trace := map[string]any{
		"#meta": map[string]any{"format": "ITF", "source": filepath.Base(m.file), "status": status, "description": "Created by goint", "format-description": "https://apalache-mc.org/docs/adr/015adr-trace.html"},
		"vars":  vars, "states": states,
	}
	if t.Loop != nil {
		trace["loop"] = *t.Loop
	}
	return json.Marshal(trace)
}

// actionName is what a trace calls a step that takes no action with a name.
func actionName(s goint.Step, first bool) string {
	if first {
		return cmp.Or(s.Action, "init")
	}
	return cmp.Or(s.Action, "step")
}

// parseSeed turns the seed of an option into a number. Without one it is random.
func parseSeed(seed string) (uint64, error) {
	if seed == "" {
		return rand.Uint64(), nil
	}
	n, err := strconv.ParseUint(seed, 0, 64)
	if err != nil {
		return 0, fmt.Errorf("the seed %q is not a whole number from 0 to %d", seed, uint64(1<<64-1))
	}
	return n, nil
}

// spread turns neighboring seeds into distant ones (splitmix64). goint gives each
// run the seed after that of the run before, so that seeds 1 and 2 would share
// nearly all runs, and vergo hunt would try the same ones again and again.
func spread(seed uint64) uint64 {
	z := seed + 0x9e3779b97f4a7c15
	z = (z ^ z>>30) * 0xbf58476d1ce4e5b9
	z = (z ^ z>>27) * 0x94d049bb133111eb
	return z ^ z>>31
}

// invariants reads an option that can have several expressions with commas
// between them. All must be true.
func invariants(text string) []string {
	if strings.Contains(text, ",") {
		text = "and(" + text + ")"
	}
	return one(text)
}

func one(name string) []string {
	if name == "" {
		return nil
	}
	return []string{name}
}

// simulate takes random runs. A failure in the initial state of every run is an
// error, because then nothing was checked.
// The Seed of the result is the one of the option, which repeats all runs.
func (m *model) simulate(ctx context.Context, option string, o goint.SimulateOptions) (*goint.SimulateResult, error) {
	seed, err := parseSeed(option)
	if err != nil {
		return nil, err
	}
	o.Seed = spread(seed)
	if o.Samples < 0 || o.MaxSteps < 0 {
		return nil, errors.New("the numbers of runs and steps must not be negative")
	}
	o.MaxSteps = cmp.Or(o.MaxSteps, 20)
	r, err := m.Simulate(ctx, o)
	if err != nil {
		if ctx.Err() != nil {
			return nil, ctx.Err()
		}
		return nil, modelErrors(err)
	}
	r.Seed = seed
	if r.Trace == nil && r.Impossible == r.Samples {
		return nil, errors.New("the model has no initial state: init was not possible in any run")
	}
	return r, nil
}

type GenerateOpts struct {
	Spec, Main, Invariant, OutDir string
	Traces, MaxSamples, MaxSteps  int
	Seed                          string
}

type GenerateResult struct {
	TraceFiles []string
	Seed       string
}

// GenerateMBT writes the longest of some random runs, one to a file. The
// directory must not have traces yet, so that old ones cannot be counted as
// results of this run.
func (Goint) GenerateMBT(ctx context.Context, opts GenerateOpts) (*GenerateResult, error) {
	if opts.Traces <= 0 {
		return nil, errors.New("the number of traces must be positive")
	}
	if err := newTraceDir(opts.OutDir); err != nil {
		return nil, err
	}
	m, err := load(ctx, goint.Spec{File: opts.Spec, Module: opts.Main, Invariants: invariants(opts.Invariant)})
	if err != nil {
		return nil, err
	}
	r, err := m.simulate(ctx, opts.Seed, goint.SimulateOptions{Samples: max(opts.MaxSamples, opts.Traces), MaxSteps: opts.MaxSteps, Traces: opts.Traces})
	if err != nil {
		return nil, err
	}
	if len(r.Violated) > 0 {
		files, err := m.write(opts.OutDir, "violation", r.Trace)
		if err != nil {
			return nil, err
		}
		return nil, &InvariantError{Invariant: opts.Invariant, Trace: files[0]}
	}
	if len(r.Traces) != opts.Traces {
		return nil, fmt.Errorf("init was possible in only %d of %d runs of the model", len(r.Traces), r.Samples)
	}
	files, err := m.write(opts.OutDir, "ok", r.Traces...)
	if err != nil {
		return nil, err
	}
	return &GenerateResult{files, strconv.FormatUint(r.Seed, 10)}, nil
}

func newTraceDir(dir string) error {
	if dir == "" {
		return errors.New("traces need an output directory")
	}
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return fmt.Errorf("create trace directory: %w", err)
	}
	entries, err := os.ReadDir(dir)
	if err != nil {
		return err
	}
	for _, entry := range entries {
		if strings.HasSuffix(entry.Name(), ".itf.json") {
			return fmt.Errorf("trace directory %q contains an existing ITF trace: %s", dir, entry.Name())
		}
	}
	return nil
}

func (m *model) write(dir, status string, traces ...*goint.Trace) ([]string, error) {
	files := make([]string, len(traces))
	for i, t := range traces {
		data, err := m.itf(status, t, true)
		if err != nil {
			return nil, err
		}
		files[i] = filepath.Join(dir, fmt.Sprintf("trace_%d.itf.json", i))
		if err := os.WriteFile(files[i], data, 0o600); err != nil {
			return nil, err
		}
	}
	return files, nil
}

// InvariantError reports that the model broke its own invariant, so its
// traces cannot be used as tests.
type InvariantError struct {
	Invariant string
	Trace     string // The file with the steps.
}

func (e *InvariantError) Error() string {
	return fmt.Sprintf("the model breaks its own invariant %s", e.Invariant)
}

type SimOpts struct {
	Spec, Main, Invariant string
	Samples, MaxSteps     int
	Seed                  string
	NameSteps             bool // Record the action and picks of each step in the trace.
}

type SimResult struct {
	Failure  *ModelFailure
	Status   string
	Seed     string
	Duration time.Duration
	Longest  int // Steps of the longest run.
	// Trace is the run that broke the invariant, or else a longest one.
	Trace json.RawMessage
}

// NoSteps explains a simulation whose Longest is 0. Its invariant was checked
// in initial states only.
const NoSteps = "no random run of the model took a step" + onlyInitial

// StuckModel explains a bounded check whose result is Stuck.
const StuckModel = "the model never takes a step" + onlyInitial

const onlyInitial = `, so the invariant was only checked at the start.
Every action of the model is impossible in its initial state. A common reason is a nondet in step that picks from a set which is still empty. That stops the actions that do not use it too. Move such a nondet into the action that needs it.`

// Simulate checks an invariant in random runs.
func (Goint) Simulate(ctx context.Context, opts SimOpts) (*SimResult, error) {
	start := time.Now()
	m, err := load(ctx, goint.Spec{File: opts.Spec, Module: opts.Main, Invariants: invariants(opts.Invariant)})
	if err != nil {
		return nil, err
	}
	r, err := m.simulate(ctx, opts.Seed, goint.SimulateOptions{Samples: opts.Samples, MaxSteps: opts.MaxSteps, Traces: 1})
	if err != nil {
		return nil, err
	}
	result := &SimResult{Status: "simulated", Seed: cmp.Or(opts.Seed, strconv.FormatUint(r.Seed, 10)), Longest: r.Longest}
	if len(r.Violated) == 0 {
		result.Trace, err = m.itf("ok", r.Traces[0], opts.NameSteps)
	} else {
		result.Status, result.Longest = "refuted", len(r.Trace.States)-1
		result.Trace, err = m.itf("violation", r.Trace, opts.NameSteps)
		result.Failure = &ModelFailure{Mode: "sim", Seed: result.Seed, Samples: opts.Samples, MaxSteps: opts.MaxSteps, ITF: result.Trace}
	}
	result.Duration = time.Since(start)
	return result, err
}

type ObservationOpts struct {
	Spec, Main, Observation string
	Samples, MaxSteps       int
	Seed                    string
}

type ObservationResult struct {
	Name     string
	Reached  bool
	Seed     string
	Duration time.Duration
}

// CheckObservation looks for a state with the observation in random runs.
func (Goint) CheckObservation(ctx context.Context, opts ObservationOpts) (*ObservationResult, error) {
	start := time.Now()
	if strings.TrimSpace(opts.Observation) == "" || strings.Contains(opts.Observation, ",") {
		return nil, errors.New("an observation check requires one observation name")
	}
	m, err := load(ctx, goint.Spec{File: opts.Spec, Module: opts.Main, Observations: one(opts.Observation)})
	if err != nil {
		return nil, err
	}
	r, err := m.simulate(ctx, opts.Seed, goint.SimulateOptions{Samples: opts.Samples, MaxSteps: opts.MaxSteps, StopWhenObserved: true})
	if err != nil {
		return nil, err
	}
	return &ObservationResult{opts.Observation, len(r.Observed) > 0, strconv.FormatUint(r.Seed, 10), time.Since(start)}, nil
}

// CheckObservations checks each goal on its own.
func (g Goint) CheckObservations(ctx context.Context, spec, main string, observations []string, samples, maxSteps int, seed string) ([]ObservationResult, error) {
	results := make([]ObservationResult, 0, len(observations))
	for _, name := range observations {
		result, err := g.CheckObservation(ctx, ObservationOpts{spec, main, name, samples, maxSteps, seed})
		if err != nil {
			return nil, err
		}
		results = append(results, *result)
	}
	return results, nil
}

// VerifyBMC visits every state that the model reaches in at most opts.MaxSteps steps.
func (Goint) VerifyBMC(ctx context.Context, opts BMCOpts) (*BMCResult, error) {
	start := time.Now()
	if opts.Invariant == "" || opts.MaxSteps <= 0 || opts.RequireSelectors && !validBMCSelectors(opts.Main, opts.Invariant) {
		return nil, errors.New("bounded safety requires an invariant and a positive bound, and with observations also a module")
	}
	m, err := load(ctx, goint.Spec{File: opts.Spec, Module: opts.Main, Invariants: invariants(opts.Invariant)})
	if err != nil {
		return nil, err
	}
	r, err := m.check(ctx, goint.CheckOptions{MaxSteps: opts.MaxSteps})
	if err != nil {
		return nil, endless(err)
	}
	result := &BMCResult{Status: "checked_bounded", Stuck: r.Stuck}
	if len(r.Violations) > 0 {
		trace, err := m.itf("violation", r.Violations[0].Trace, true)
		if err != nil {
			return nil, err
		}
		result.Status, result.Failure = "refuted", &ModelFailure{Mode: "verify", Backend: BackendGoint, MaxSteps: opts.MaxSteps, ITF: trace}
	} else if err := finished(r); err != nil {
		return nil, err
	}
	result.Duration = time.Since(start)
	return result, nil
}

// CheckBMCObservation finds a shortest run to a state in which one named
// observation is true. It checks no invariant, so a violation cannot count as a
// witness. Check safety separately.
func (Goint) CheckBMCObservation(ctx context.Context, opts BMCOpts, name string) (*BMCObservationResult, error) {
	start := time.Now()
	if !validBMCSelectors(opts.Main, name) || opts.MaxSteps <= 0 {
		return nil, errors.New("bounded observation requires a module, observation identifier and positive safety bound")
	}
	m, err := load(ctx, goint.Spec{File: opts.Spec, Module: opts.Main, Observations: one(name)})
	if err != nil {
		return nil, err
	}
	r, err := m.check(ctx, goint.CheckOptions{MaxSteps: opts.MaxSteps, StopWhenObserved: true})
	if err != nil {
		return nil, endless(err)
	}
	result := &BMCObservationResult{}
	if len(r.Observed) == 0 {
		if err := finished(r); err != nil {
			return nil, err
		}
		result.Duration = time.Since(start)
		return result, nil
	}
	trace, err := m.itf("observed", r.Observed[0].Trace, false)
	if err != nil {
		return nil, err
	}
	step, err := ValidateGointWitness(trace, opts.MaxSteps)
	if err != nil {
		return nil, fmt.Errorf("observation %q: %w", name, err)
	}
	result.Reached, result.Step, result.ITF, result.Duration = true, step, trace, time.Since(start)
	return result, nil
}

func (m *model) check(ctx context.Context, o goint.CheckOptions) (*goint.CheckResult, error) {
	o.MaxHeap = maxCheckHeap
	r, err := m.Check(ctx, o)
	switch {
	case ctx.Err() != nil:
		return nil, ctx.Err()
	case err != nil:
		return nil, modelErrors(err)
	case len(r.Errors) > 0 && len(r.Violations) == 0:
		return nil, modelErrors(r.Errors[0])
	}
	return r, nil
}

// endless says what to do about a choice from a set without an end, which a
// search of every state cannot make.
func endless(err error) error {
	var found *ModelErrors
	if errors.As(err, &found) && found.List[0].Code == "QNT501" {
		return fmt.Errorf("%w\nVergo visits each state, so it cannot choose from a set without an end. Choose from a finite set, or %s", err, useApalache)
	}
	return err
}

// finished reports whether a search visited every state within its bound. If it
// ran out of memory, it has not answered the question.
func finished(r *goint.CheckResult) error {
	if r.Complete || r.Limit == goint.StepsLimit {
		return nil
	}
	return fmt.Errorf("the check did not finish: it ran out of memory after %d states, which are all with fewer than %d steps. Make the model smaller or the bound lower, or %s", r.States, max(1, r.Steps), useApalache)
}

// ModelErrors says why a model could not be run.
type ModelErrors struct{ List []ModelError }

// ModelError is one of them. File is empty if the place is unknown.
type ModelError struct {
	Code      string // That of Quint, such as QNT404, or empty.
	Text      string
	File      string
	Line, Col int // Counted from one.
}

func (e *ModelErrors) Error() string {
	var out []string
	for _, m := range e.List {
		text := m.Text
		if m.Code != "" {
			text = "[" + m.Code + "] " + text
		}
		if m.File != "" {
			text += fmt.Sprintf(" (%s:%d:%d)", filepath.Base(m.File), m.Line, m.Col)
		}
		if !slices.Contains(out, text) {
			out = append(out, text)
		}
	}
	return "the model has a mistake: " + strings.Join(out, "\n")
}

// modelErrors turns the errors of goint about a model into ModelErrors.
func modelErrors(err error) error {
	var list goint.Mistakes
	var run *goint.RunError
	switch {
	case errors.As(err, &list):
	case errors.As(err, &run):
		list = goint.Mistakes{&run.Mistake}
	default:
		return err
	}
	out := &ModelErrors{}
	for _, m := range list {
		out.List = append(out.List, ModelError{m.Code, m.Message, m.Pos.File, m.Pos.Line, m.Pos.Column})
	}
	return out
}
