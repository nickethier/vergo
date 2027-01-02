package quint

import (
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/pkg/itf"
)

func outlineSteps(o *Outline) []string {
	var steps []string
	for _, a := range o.Actions {
		var picks []string
		for _, p := range a.Picks {
			picks = append(picks, p.Name)
		}
		steps = append(steps, fmt.Sprint(a.Name, picks))
	}
	slices.Sort(steps)
	return steps
}

func TestReadOutline(t *testing.T) {
	o, err := Goint{}.Outline(t.Context(), "testdata/steps.qnt", "", "")
	if err != nil {
		t.Fatal(err)
	}
	if got, want := fmt.Sprint(outlineSteps(o)), "[add[by more] choice[] dec[] enqueue[job] inc[] wrapped[]]"; got != want {
		t.Fatalf("got steps %s, want %s", got, want)
	}
	var conditional []string
	for _, a := range o.Actions {
		if a.Conditional {
			conditional = append(conditional, a.Name)
		}
	}
	if got := strings.Join(conditional, " "); got != "dec wrapped" {
		t.Fatalf("conditional actions: %s", got)
	}
	var types []string
	for _, v := range o.Vars {
		types = append(types, v.Name+": "+v.Type.String())
	}
	for _, a := range o.Actions {
		for _, p := range a.Picks {
			types = append(types, p.Name+": "+p.Type.String())
		}
	}
	slices.Sort(types)
	want := "by: int; job: { id: int, owner: str }; jobs: Set[{ id: int, owner: str }]; mode: Busy(int) | Idle; more: Set[int]; seen: str -> int; x: int"
	if got := strings.Join(types, "; "); got != want {
		t.Fatalf("got types %s\nwant      %s", got, want)
	}
	if o.Module != "steps" || !slices.Equal(o.Predicates, []string{"safe"}) || !slices.Equal(o.Observations, []string{"filled"}) {
		t.Fatalf("got %+v", o)
	}
	// A trace could not name these steps, or a handler could not read them.
	data, err := os.ReadFile("testdata/steps.qnt")
	if err != nil {
		t.Fatal(err)
	}
	for step, want := range map[string]string{"silent": "no action name", "mixed": `"inc" can run with different`} {
		changed := strings.Replace(strings.Replace(string(data), "action step ", "action before ", 1), "action "+step+" ", "action step ", 1)
		if !strings.Contains(changed, "action step ") {
			t.Fatalf("no action %s in the fixture", step)
		}
		spec := writeFile(t, filepath.Join(t.TempDir(), "steps.qnt"), changed, 0o600)
		if _, err := (Goint{}).Outline(t.Context(), spec, "", ""); err == nil || !strings.Contains(err.Error(), want) {
			t.Fatalf("%s: got error %v", step, err)
		}
	}
}

// The outline predicts what traces record. Compare it with real traces.
func TestOutlineMatchesTraces(t *testing.T) {
	r := Goint{}
	for _, spec := range []string{
		"testdata/steps.qnt",
		"../../../examples/distributed/outbox/verify/outbox.qnt",
		"../../../examples/distributed/fenced/verify/fenced.qnt",
		"../../../examples/distributed/probe/verify/probe.qnt",
	} {
		t.Run(filepath.Base(spec), func(t *testing.T) {
			o, err := r.Outline(t.Context(), spec, "", "safe")
			if err != nil {
				t.Fatal(err)
			}
			generated, err := r.GenerateMBT(t.Context(), GenerateOpts{Spec: spec, OutDir: t.TempDir(), Traces: 200, MaxSteps: 40, Seed: "3"})
			if err != nil {
				t.Fatal(err)
			}
			seen := map[string]bool{}
			for _, path := range generated.TraceFiles {
				tr, err := itf.ReadFile(path)
				if err != nil {
					t.Fatal(err)
				}
				for _, s := range tr.States[1:] {
					seen[fmt.Sprint(s.Action, s.Picks.Keys())] = true
				}
				for _, v := range o.Vars {
					if _, ok := tr.States[0].Vars[v.Name]; !ok || len(o.Vars) != len(tr.States[0].Vars) {
						t.Fatalf("outline variables %v differ from the trace", o.Vars)
					}
				}
			}
			var got []string
			for step := range seen {
				got = append(got, step)
			}
			slices.Sort(got)
			if want := outlineSteps(o); !slices.Equal(got, want) {
				t.Fatalf("traces have %v, outline has %v", got, want)
			}
		})
	}
}
