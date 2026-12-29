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
	data, err := os.ReadFile("testdata/steps.ir.json")
	if err != nil {
		t.Fatal(err)
	}
	o, err := readOutline(data)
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
	want := "by: int; job: { id: int, owner: str }; jobs: Set[{ id: int, owner: str }]; mode: Idle | Busy(int); more: Set[int]; seen: str -> int; x: int"
	if got := strings.Join(types, "; "); got != want {
		t.Fatalf("got types %s\nwant      %s", got, want)
	}
	if o.Module != "steps" || !slices.Equal(o.Predicates, []string{"safe"}) || !slices.Equal(o.Observations, []string{"filled"}) {
		t.Fatalf("got %+v", o)
	}
	// A trace could not name these steps, or a handler could not read them.
	for step, want := range map[string]string{"silent": "no action name", "mixed": `"inc" can run with different`} {
		changed := strings.Replace(string(data), `"name":"step"}}`, fmt.Sprintf(`"name":%q}}`, step), 1)
		if changed == string(data) {
			t.Fatal("no step selector in the fixture")
		}
		if _, err := readOutline([]byte(changed)); err == nil || !strings.Contains(err.Error(), want) {
			t.Fatalf("%s: got error %v", step, err)
		}
	}
	for _, bad := range []string{"", "{}", strings.Replace(string(data), `"errors":[]`, `"errors":[{}]`, 1)} {
		if _, err := readOutline([]byte(bad)); err == nil {
			t.Fatal("accepted an unusable compilation")
		}
	}
}

// The outline predicts what Quint records. Compare it with real traces.
func TestOutlineMatchesTraces(t *testing.T) {
	r, err := Resolve()
	if err != nil {
		if os.Getenv("VERGO_REQUIRE_QUINT") == "1" {
			t.Fatal(err)
		}
		t.Skip(err)
	}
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
