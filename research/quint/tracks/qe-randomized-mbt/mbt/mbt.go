// Package mbt replays Quint randomized traces against Go drivers inside
// testing/synctest bubbles, and accounts for what the traces covered.
package mbt

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os/exec"
	"path/filepath"
	"reflect"
	"slices"
	"sort"
	"strconv"
	"strings"
	"testing"
	"testing/synctest"
	"time"

	"github.com/nickethier/vergo/research/quint/tracks/qe-randomized-mbt/itf"
)

// Driver maps model actions onto a SUT. It is always called from inside a
// synctest bubble. Snapshot must marshal to a JSON object keyed by model variable
// names (sets as sorted arrays, integers as JSON numbers).
type Driver[S any] interface {
	Reset(picks itf.Picks) error
	Step(action string, picks itf.Picks) error
	Snapshot() S
	// Close must stop every goroutine the driver started; a synctest bubble
	// cannot exit while goroutines are blocked.
	Close()
}

// Options configure a replay.
type Options struct {
	// Observe restricts comparison to these model variables. Empty compares all.
	// Model variables the SUT cannot expose (hidden state) are left out.
	Observe []string
}

// Mismatch is the first divergence of a trace.
type Mismatch struct {
	Trace  int
	Step   int
	Action string
	Picks  itf.Picks
	Fields []string // field-level diff lines: "path: want X, got Y"
}

func (m *Mismatch) Error() string {
	return fmt.Sprintf("trace %d step %d %s %v: %s", m.Trace, m.Step, m.Action, m.Picks, strings.Join(m.Fields, "; "))
}

// Result is the outcome of replaying one trace.
type Result struct {
	Trace    int
	Steps    int // steps replayed before the first mismatch (inclusive)
	Mismatch *Mismatch
	Err      error // driver/harness failure, not an SUT divergence
}

// Report aggregates a campaign for one SUT variant.
type Report struct {
	Traces      int
	Caught      int // traces with a mismatch
	DriverErrs  int
	First       *Mismatch // first mismatch in trace order
	CaughtBy    map[string]int
	ReplayTime  time.Duration
	StepsPlayed int
	Results     []Result
}

// Run replays every trace in its own synctest bubble against a fresh driver.
func Run[S any](t *testing.T, traces []itf.Trace, newDriver func() Driver[S], opt Options) Report {
	t.Helper()
	rep := Report{Traces: len(traces), CaughtBy: map[string]int{}}
	start := time.Now()
	for i, tr := range traces {
		var res Result
		synctest.Test(t, func(t *testing.T) { res = replay(i, tr, newDriver(), opt) })
		rep.Results = append(rep.Results, res)
		rep.StepsPlayed += res.Steps
		switch {
		case res.Err != nil:
			rep.DriverErrs++
		case res.Mismatch != nil:
			rep.Caught++
			rep.CaughtBy[res.Mismatch.Action]++
			if rep.First == nil {
				rep.First = res.Mismatch
			}
		}
	}
	rep.ReplayTime = time.Since(start)
	return rep
}

func replay[S any](index int, tr itf.Trace, d Driver[S], opt Options) (res Result) {
	res.Trace = index
	defer func() {
		if r := recover(); r != nil {
			res.Err = fmt.Errorf("driver panic: %v", r)
		}
		d.Close()
		synctest.Wait()
	}()
	for i, step := range tr.Steps {
		var err error
		if i == 0 {
			err = d.Reset(step.Picks)
		} else {
			err = d.Step(step.Action, step.Picks)
		}
		if err != nil {
			res.Err = fmt.Errorf("trace %d step %d %s %v: %w", index, i, step.Action, step.Picks, err)
			return
		}
		synctest.Wait() // every goroutine the action woke runs to a durable block
		res.Steps = i + 1
		got, err := toMap(d.Snapshot())
		if err != nil {
			res.Err = fmt.Errorf("trace %d step %d snapshot: %w", index, i, err)
			return
		}
		want := step.Fields
		if len(opt.Observe) > 0 {
			want = project(want, opt.Observe)
		}
		if fields := diff("", want, got, nil); len(fields) != 0 {
			res.Mismatch = &Mismatch{index, i, step.Action, step.Picks, fields}
			return
		}
	}
	return
}

func project(m map[string]any, keys []string) map[string]any {
	out := make(map[string]any, len(keys))
	for _, k := range keys {
		if v, ok := m[k]; ok {
			out[k] = v
		}
	}
	return out
}

func toMap(v any) (map[string]any, error) {
	raw, err := json.Marshal(v)
	if err != nil {
		return nil, err
	}
	d := json.NewDecoder(bytes.NewReader(raw))
	d.UseNumber()
	var out map[string]any
	if err := d.Decode(&out); err != nil {
		return nil, err
	}
	return out, nil
}

func diff(path string, want, got any, dst []string) []string {
	w, wok := want.(map[string]any)
	g, gok := got.(map[string]any)
	if wok && gok {
		keys := make([]string, 0, len(w)+len(g))
		for k := range w {
			keys = append(keys, k)
		}
		for k := range g {
			if _, ok := w[k]; !ok {
				keys = append(keys, k)
			}
		}
		slices.Sort(keys)
		for _, k := range keys {
			field := k
			if path != "" {
				field = path + "." + k
			}
			wv, wp := w[k]
			gv, gp := g[k]
			switch {
			case !wp:
				dst = append(dst, fmt.Sprintf("%s: unexpected %s", field, itf.Canon(gv)))
			case !gp:
				dst = append(dst, fmt.Sprintf("%s: missing; want %s", field, itf.Canon(wv)))
			default:
				dst = diff(field, wv, gv, dst)
			}
		}
		return dst
	}
	ws, wl := want.([]any)
	gs, gl := got.([]any)
	if wl && gl {
		if len(ws) != len(gs) {
			return append(dst, fmt.Sprintf("%s: want %s, got %s", path, itf.Canon(want), itf.Canon(got)))
		}
		for i := range ws {
			dst = diff(path+"["+strconv.Itoa(i)+"]", ws[i], gs[i], dst)
		}
		return dst
	}
	if !reflect.DeepEqual(want, got) {
		dst = append(dst, fmt.Sprintf("%s: want %s, got %s", path, itf.Canon(want), itf.Canon(got)))
	}
	return dst
}

// Campaign describes one `quint run --mbt --n-traces` generation.
type Campaign struct {
	Spec     string // path to .qnt
	Main     string // module
	Seed     int
	NTraces  int
	MaxSteps int
}

// Generate runs Quint into dir (use t.TempDir()) and returns the traces and wall time.
func Generate(c Campaign, dir string) ([]itf.Trace, time.Duration, error) {
	start := time.Now()
	args := []string{"run", c.Spec, "--main=" + c.Main, "--backend=rust", "--mbt",
		"--seed=" + strconv.Itoa(c.Seed),
		"--n-traces=" + strconv.Itoa(c.NTraces),
		"--max-samples=" + strconv.Itoa(c.NTraces), // with --seed Quint defaults max-samples to 1
		"--max-steps=" + strconv.Itoa(c.MaxSteps),
		"--verbosity=0",
		"--out-itf=" + filepath.Join(dir, "trace_{seq}.itf.json")}
	if out, err := exec.Command("quint", args...).CombinedOutput(); err != nil {
		return nil, 0, fmt.Errorf("quint %s: %w\n%s", strings.Join(args, " "), err, out)
	}
	elapsed := time.Since(start)
	traces, err := itf.ReadDir(dir)
	if err != nil {
		return nil, 0, err
	}
	if len(traces) != c.NTraces {
		return nil, 0, fmt.Errorf("want %d traces, quint wrote %d", c.NTraces, len(traces))
	}
	return traces, elapsed, nil
}

// Coverage counts what the generated traces exercise, independent of any SUT.
type Coverage struct {
	Steps    map[string]int // action -> steps across all traces
	Traces   map[string]int // action -> traces containing it at least once
	Outcomes map[string]int // "action/ok=true|false" when the model has an outcome field
	Total    int
}

// Cover accounts action coverage. outcomeField is the model variable holding
// the boolean result of the last action ("" to skip outcome accounting).
func Cover(traces []itf.Trace, outcomeField string) Coverage {
	c := Coverage{Steps: map[string]int{}, Traces: map[string]int{}, Outcomes: map[string]int{}}
	for _, tr := range traces {
		seen := map[string]bool{}
		for _, s := range tr.Steps[1:] {
			c.Total++
			c.Steps[s.Action]++
			seen[s.Action] = true
			if b, ok := s.Fields[outcomeField].(bool); ok {
				c.Outcomes[fmt.Sprintf("%s/ok=%t", s.Action, b)]++
			}
		}
		for a := range seen {
			c.Traces[a]++
		}
	}
	return c
}

// Reaching counts traces that contain at least one state satisfying pred,
// i.e. how many of the generated traces actually exercise a scenario.
func Reaching(traces []itf.Trace, pred func(fields map[string]any) bool) int {
	n := 0
	for _, tr := range traces {
		for _, s := range tr.Steps {
			if pred(s.Fields) {
				n++
				break
			}
		}
	}
	return n
}

// Histogram renders steps(traces) per action in a stable order.
func (c Coverage) Histogram() string {
	names := make([]string, 0, len(c.Steps))
	for a := range c.Steps {
		names = append(names, a)
	}
	sort.Strings(names)
	parts := make([]string, 0, len(names))
	for _, a := range names {
		parts = append(parts, fmt.Sprintf("%s=%d(%dtr)", a, c.Steps[a], c.Traces[a]))
	}
	return strings.Join(parts, " ")
}

// OutcomeHistogram renders action/ok counts in a stable order.
func (c Coverage) OutcomeHistogram() string {
	names := make([]string, 0, len(c.Outcomes))
	for a := range c.Outcomes {
		names = append(names, a)
	}
	sort.Strings(names)
	parts := make([]string, 0, len(names))
	for _, a := range names {
		parts = append(parts, fmt.Sprintf("%s=%d", a, c.Outcomes[a]))
	}
	return strings.Join(parts, " ")
}

// SortedKeys returns map keys sorted, the canonical encoding of a Quint Set[str] in a snapshot.
func SortedKeys[V any](m map[string]V) []string {
	out := make([]string, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	slices.Sort(out)
	return out
}
