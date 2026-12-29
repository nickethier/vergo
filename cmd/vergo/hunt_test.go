package main

import (
	"errors"
	"fmt"
	"io"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/itf"
)

const huntCampaign = `package counter
import (
 "context"
 "testing"
 "github.com/nickethier/vergo/pkg/mbt"
 "github.com/nickethier/vergo/pkg/itf"
)
type driver struct { n int }
func (d *driver) Reset(context.Context)error{return nil}
func (d *driver) Close()error{return nil}
func (d *driver) Step(_ context.Context, action string, picks itf.Picks) error {
 if action=="inc" {d.n++; BUG}
 return nil
}
func (d *driver) Snapshot(context.Context)(map[string]int,error){return map[string]int{"n":d.n},nil}
func TestCounter(t *testing.T){
 mbt.Run(t,mbt.Config[map[string]int]{
   Spec:"counter.qnt",Module:"counter",Invariant:"safe", Seed:"1",Traces:2, MaxSteps:6,
   NewDriver:func()mbt.Driver[map[string]int]{return &driver{}},
 })
}
`

func huntFixture(t *testing.T, bug string) string {
	t.Helper()
	requireQuint(t)
	root := newMultiEngineModule(t)
	writeModuleFile(t, root, "vergo.yaml", `version: 1
targets:
  - name: counter
    engine: go-conformance
    package: .
    race: false
    tests: [TestCounter]
`)
	writeModuleFile(t, root, "counter_test.go", strings.Replace(huntCampaign, "BUG", bug, 1))
	writeModuleFile(t, root, "counter.qnt", `module counter {
 var n: int
 action init = n' = 0
 action inc = n' = n+1
 action idle = n' = n
 action step = any { inc, idle }
 val safe = n >= 0
}`)
	return root
}

func huntCounter(root string, args ...string) (huntReport, string, error) {
	got, human, err := huntModule(root, append([]string{"-target", "counter"}, args...), io.Discard)
	report, _ := got.(huntReport)
	return report, human, err
}

func TestHuntFindsRareFailure(t *testing.T) {
	// The test has runs of 6 steps, and the bug needs 14.
	root := huntFixture(t, "if d.n==14 {d.n++}")
	if _, human, err := verifyModule(root, nil, false, nil); err != nil {
		t.Fatalf("the normal check found the bug: %v %s", err, human)
	}
	var original string
	for range 2 {
		report, human, err := huntCounter(root, "-seed", "7", "-time", "2m")
		if !errors.Is(err, errDivergence) || report.Status != "diverged" || report.Failure == nil {
			t.Fatalf("hunt: %+v %v\n%s", report, err, human)
		}
		for _, want := range []string{"n   model 14   code 15", "Run these steps again: vergo replay -target counter -test TestCounter " + report.Artifact, "The seed was 7."} {
			if !strings.Contains(human, want) {
				t.Errorf("no %q in\n%s", want, human)
			}
		}
		tr, err := itf.ReadFile(report.Artifact)
		if err != nil || len(tr.States) != 15 {
			t.Fatalf("saved run: %v %v", tr, err)
		}
		tr, err = itf.ReadFile(report.Original)
		if err != nil {
			t.Fatal(err)
		}
		found := tr.ExecutionSHA256()
		if original != "" && found != original {
			t.Fatal("the same seed led to another run")
		}
		original = found
		if _, _, err := replayModule(root, []string{"-target", "counter", report.Artifact}); !errors.Is(err, errDivergence) {
			t.Fatalf("replay: %v", err)
		}
	}
}

func TestHuntPasses(t *testing.T) {
	root := huntFixture(t, "")
	report, human, err := huntCounter(root, "-time", "4s", "-steps", "9")
	if err != nil || report.Status != "passed" || report.Hunt.Runs < 100 || report.Hunt.Longest != 9 || report.Hunt.Distinct == 0 || report.Seed == 0 {
		t.Fatalf("hunt: %+v %+v %v", report, report.Hunt, err)
	}
	if !strings.Contains(human, "counter TestCounter: no run failed") || !strings.Contains(human, "This is a test, not a proof.") {
		t.Fatal(human)
	}
	if files, err := filepath.Glob(filepath.Join(root, ".vergo/failures/*")); err != nil || len(files) != 0 {
		t.Fatalf("saved failures: %v %v", files, err)
	}
}

func TestHuntSurvivesTheCode(t *testing.T) {
	defer func(d time.Duration) { hangs = d }(hangs)
	hangs = 3 * time.Second
	for _, tc := range []struct{ name, bug, status, text string }{
		{"crash", `if d.n==4 {wait:=make(chan int); go func(){panic("lost the count")}(); <-wait}`, "crashed", "panic: lost the count"},
		{"race", "if d.n==4 {go func(){d.n=4}(); d.n=4}", "race", "WARNING: DATA RACE"},
		{"hang", "for d.n==4 {}", "hung", "the code never finished"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			root := huntFixture(t, tc.bug)
			if tc.status == "race" {
				writeModuleFile(t, root, "vergo.yaml", strings.Replace(readModuleFile(t, root, "vergo.yaml"), "race: false", "race: true", 1))
			}
			report, human, err := huntCounter(root, "-seed", "7", "-time", "2m")
			if !errors.Is(err, errDivergence) || report.Status != tc.status || report.Hunt.Runs == 0 || !strings.Contains(human, tc.text) {
				t.Fatalf("hunt: %+v %v\n%s", report, err, human)
			}
			// The run ends with the step that does it.
			tr, err := itf.ReadFile(report.Artifact)
			if err != nil {
				t.Fatal(err)
			}
			last := tr.States[len(tr.States)-1]
			if last.Action != "inc" || fmt.Sprint(last.Vars["n"]) != "4" {
				t.Fatalf("the saved run ends with %+v", last)
			}
		})
	}
}

func TestHuntErrors(t *testing.T) {
	root := huntFixture(t, "")
	for _, args := range [][]string{{"extra"}, {"-time", "1ms"}, {"-steps", "-1"}, {"-seed", "-1"}} {
		if _, _, err := huntCounter(root, args...); err == nil || !strings.Contains(err.Error(), "vergo hunt -target ID") {
			t.Errorf("%v: %v", args, err)
		}
	}
	campaign := readModuleFile(t, root, "counter_test.go")
	writeModuleFile(t, root, "counter.qnt", strings.Replace(readModuleFile(t, root, "counter.qnt"), "n >= 0", "n < 9", 1))
	report, human, err := huntCounter(root, "-time", "1m")
	if !errors.Is(err, errDivergence) || report.Status != "model_violation" || report.Failure == nil {
		t.Errorf("model violation: %+v %v\n%s", report, err, human)
	}
	writeModuleFile(t, root, "counter_test.go", strings.Replace(campaign, `Seed:"1",Traces:2, MaxSteps:6`, `SavedOnly:true,RegressionsDir:"saved"`, 1))
	writeModuleFile(t, root, "saved/case.itf.json", `{"states":[{"n":0},{"n":1,"mbt::actionTaken":"inc"}]}`)
	if _, _, err := huntCounter(root, "-time", "10s"); err == nil || errors.Is(err, errDivergence) || !strings.Contains(err.Error(), "only replays saved runs") {
		t.Errorf("saved runs only: %v", err)
	}
}
