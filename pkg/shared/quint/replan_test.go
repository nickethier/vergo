package quint

import (
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/pkg/itf"
)

const instanceModel = `// Ünïcode 🙂 before the module moves byte offsets.
module queue {
  const LIMIT: int
  type Job = Small(int) | Big
  var waiting: List[Job]
  var done: Set[Job]
  action init = { nondet first = Set(Small(1), Big).oneOf() all { waiting' = [first], done' = Set() } }
  action enqueue(job: Job): bool = all { waiting.length() < LIMIT, waiting' = waiting.append(job), done' = done }
  action take = all { waiting.length() > 0, waiting' = waiting.tail(), done' = done.union(Set(waiting[0])) }
  action step = any { { nondet job = Set(Small(1), Small(2), Big).oneOf() enqueue(job) }, take }
}
module main { import queue(LIMIT = 3).* }
`

func stepsOf(tr *itf.Trace) []PlannedStep {
	var steps []PlannedStep
	for _, s := range tr.States[1:] {
		p := PlannedStep{s.Action, map[string]any{}}
		for _, name := range s.Picks.Keys() {
			p.Picks[name], _ = s.Picks.Raw(name)
		}
		steps = append(steps, p)
	}
	return steps
}

func actions(tr *itf.Trace) string {
	var names []string
	for _, s := range tr.States[1:] {
		names = append(names, ShortName(s.Action))
	}
	return strings.Join(names, " ")
}

func TestReplan(t *testing.T) {
	r := Goint{}
	dir := t.TempDir()
	writeFile(t, filepath.Join(dir, "main.qnt"), instanceModel, 0o600)
	for _, tc := range []struct{ name, spec, main string }{
		{"picks of every kind", "testdata/steps.qnt", ""},
		{"instance", filepath.Join(dir, "main.qnt"), "main"},
		{"import", "../../../examples/distributed/counter/counter.qnt", "counter"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			gen, err := r.GenerateMBT(t.Context(), GenerateOpts{Spec: tc.spec, Main: tc.main, OutDir: t.TempDir(), Traces: 1, MaxSteps: 8, Seed: "5"})
			if err != nil {
				t.Fatal(err)
			}
			want, err := itf.ReadFile(gen.TraceFiles[0])
			if err != nil {
				t.Fatal(err)
			}
			steps := stepsOf(want)
			all := []int{0, 1, 2, 3, 4, 5, 6, 7}[:len(steps)]
			got, err := r.Replan(t.Context(), ReplanOpts{
				Spec: tc.spec, Main: tc.main, OutDir: t.TempDir(), Steps: steps, Plans: [][]int{all, all[:2]}, Samples: 60, Seed: "1",
			})
			if err != nil {
				t.Fatal(err)
			}
			same, short := 0, 0
			for _, path := range got.TraceFiles {
				tr, err := itf.ReadFile(path)
				if err != nil {
					t.Fatal(err)
				}
				if !strings.HasPrefix(actions(want), actions(tr)) {
					t.Fatalf("actions %s do not follow %s", actions(tr), actions(want))
				}
				if !slices.Equal(tr.Vars, want.Vars) || len(tr.States[0].Vars) != len(want.States[0].Vars) {
					t.Fatalf("variables %v, want %v", tr.Vars, want.Vars)
				}
				if tr.ExecutionSHA256() == want.ExecutionSHA256() {
					same++
				}
				if len(tr.States) == 3 {
					short++
				}
			}
			if same == 0 || short == 0 {
				t.Fatalf("%d runs repeat the steps, and %d follow the shorter plan", same, short)
			}
		})
	}
}

// A step that breaks the invariant ends a run, and a plan that the model does
// not allow gives none.
func TestReplanLimits(t *testing.T) {
	spec := writeFile(t, filepath.Join(t.TempDir(), "m.qnt"), "module m {\n var x: int\n action init = x' = 0\n action inc = x' = x + 1\n action dec = all { x > 1, x' = x - 1 }\n action step = any { inc, dec }\n val small = x < 2\n}\n", 0o600)
	for plan, want := range map[string]int{"inc": 1, "inc inc": 0, "dec": 0} {
		opts := ReplanOpts{Spec: spec, Invariant: "small", OutDir: t.TempDir(), Plans: [][]int{nil}, Samples: 1, Seed: "1"}
		for i, name := range strings.Fields(plan) {
			opts.Steps = append(opts.Steps, PlannedStep{Action: name})
			opts.Plans[0] = append(opts.Plans[0], i)
		}
		if got, err := (Goint{}).Replan(t.Context(), opts); err != nil || len(got.TraceFiles) != want {
			t.Errorf("%s: %+v, %v", plan, got, err)
		}
	}
}
