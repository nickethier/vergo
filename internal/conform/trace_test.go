package conform

import (
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"slices"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/manifest"
)

func traceFixture(t *testing.T) (string, *Machine) {
	t.Helper()
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	dir := t.TempDir()
	if err := os.CopyFS(dir, os.DirFS("../../testdata/module")); err != nil {
		t.Fatal(err)
	}
	f, err := manifest.Load(dir)
	if err != nil {
		t.Fatal(err)
	}
	target := f.Targets[1]
	roots, err := core.LoadRoots(dir, target.Package, target.Machine)
	if err != nil {
		t.Fatal(err)
	}
	m, err := NewMachine(target, "linux/amd64", roots)
	if err != nil {
		t.Fatal(err)
	}
	return dir, m
}

func TestMachineTrace(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	dir, m := traceFixture(t)
	actions := []Action{{"Quota.Take", []string{"30"}}, {"Quota.Take", []string{"80"}}, {"Quota.Take", []string{"70"}}, {"Quota.Take", []string{"0"}}, {"Quota.Reset", nil}}
	want := [][]string{{"70", "true"}, {"70", "false"}, {"0", "true"}, {"0", "true"}, {"0"}}
	opts := TraceOptions{Traces: 2, Depth: 5, Seed: 42,
		Initial: func(int) ([]string, error) { return []string{"100"}, nil },
		Enabled: func(trace, step int, state []string) ([]Action, error) {
			if trace == 2 && step == 1 {
				return []Action{actions[4]}, nil
			}
			if trace == 2 {
				return []Action{actions[3]}, nil
			}
			return []Action{actions[step-1]}, nil
		},
		Observe: func(s TraceStep) error {
			expected := want[s.Step-1]
			if s.Trace == 2 {
				if s.Step == 1 {
					expected = want[4]
					if s.Before[0] != "100" {
						t.Errorf("state leaked: %v", s)
					}
				} else {
					expected = want[3]
				}
			}
			if !slices.Equal(s.Go.Results, expected) {
				t.Errorf("got %+v, expected %v", s, expected)
			}
			s.Go.Results[0] = "999"
			return nil
		}}
	out, err := m.Run(t.Context(), dir, opts)
	if err != nil || out.Completed != 2 || out.Compared != 10 || out.First != nil {
		t.Fatal(out, err)
	}
	// Change only native Go after extraction. The bug needs both prior
	// depletion and the later exact request. No subsequent call may run.
	bug := `package quota
 import "fmt"
 func init(){fmt.Print("init log")}
 type Quota struct{Remaining uint64}
 func(q Quota)Take(n uint64)(Quota,bool){
 fmt.Println("native log")
 if n==0{panic(42)}
 if n>q.Remaining{return q,false}
 q.Remaining-=n
 if n==70&&q.Remaining==0{q.Remaining++}
 return q,true
 }
 func(q Quota)Reset()Quota{return Quota{}}
 `
	if err := os.WriteFile(filepath.Join(dir, "quota.go"), []byte(bug), 0600); err != nil {
		t.Fatal(err)
	}
	out, err = m.Run(t.Context(), dir, opts)
	if err != nil || out.Failure == nil || out.Compared != 3 || out.Completed != 0 {
		t.Fatal(out, err)
	}
	if out.First.Step != 3 || out.First.Before[0] != "70" || out.First.Path != "result[0].Remaining" || len(out.Failure.Prefix) != 3 || out.Failure.Initial[0] != "100" {
		t.Fatal(out.First)
	}
}

func TestTraceSeed(t *testing.T) {
	_, m := traceFixture(t)
	opts := TraceOptions{Seed: 42, Traces: 20, Depth: 10}
	run := func() []TraceStep {
		var got []TraceStep
		opts.Observe = func(s TraceStep) error { got = append(got, s); return nil }
		echo := func(p Plan, c Case) (Observation, error) {
			o := Observation{Version: Version, ID: c.ID, Status: core.Returned, Results: []string{c.Inputs[0]}}
			if len(p.Results) == 2 {
				o.Results = append(o.Results, "false")
			}
			return o, nil
		}
		if err := m.drive(opts, echo, echo, &TraceResult{}); err != nil {
			t.Fatal(err)
		}
		return got
	}
	first := run()
	if !reflect.DeepEqual(first, run()) {
		t.Fatal("seed unstable")
	}
	opts.Seed++
	if reflect.DeepEqual(first, run()) {
		t.Fatal("ignores seed")
	}
	opts.Enabled = func(int, int, []string) ([]Action, error) { return nil, nil }
	if err := m.drive(opts, nil, nil, &TraceResult{}); err == nil {
		t.Fatal("no actions accepted")
	}
}
