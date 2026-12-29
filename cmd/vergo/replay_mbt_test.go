package main

import (
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/conformance"
	"github.com/nickethier/vergo/internal/itf"
)

const brokenCampaign = `package counter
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
 if action=="inc" {d.n+=2}
 return nil
}
func (d *driver) Snapshot(context.Context)(map[string]int,error){return map[string]int{"n":d.n},nil}
func TestCounter(t *testing.T){
 mbt.Run(t,mbt.Config[map[string]int]{
   Spec:"counter.qnt",Module:"counter",Invariant:"safe", Seed:"1",Traces:2, MaxSteps:6,
   RegressionsDir:"saved",NewDriver:func()mbt.Driver[map[string]int]{return &driver{}},
 })
}
func TestNoCampaign(t *testing.T){}
`

func TestReplayAndShrinkMBT(t *testing.T) {
	requireQuint(t)
	root := newMultiEngineModule(t)
	writeModuleFile(t, root, "vergo.yaml", `version: 1
targets:
  - name: counter
    engine: go-conformance
    package: .
    race: false
    tests: [TestCounter, TestNoCampaign]
`)
	writeModuleFile(t, root, "counter_test.go", brokenCampaign)
	writeModuleFile(t, root, "counter.qnt", `module counter {
 var n: int
 action init = n' = 0
 action inc = n' = n+1
 action idle = n' = n
 action step = any { inc, idle }
 val safe = n >= 0
}`)
	const source = "saved/case.itf.json"
	writeModuleFile(t, root, source, `{"states":[{"n":0},{"n":0,"mbt::actionTaken":"idle"},{"n":0,"mbt::actionTaken":"idle"},{"n":1,"mbt::actionTaken":"inc"},{"n":2,"mbt::actionTaken":"inc"}]}`)
	for _, args := range [][]string{{source}, {"-target", "counter", source}, {"-target", "counter", "-test", "TestUnknown", source}, {"-target", "counter", "-test", "TestNoCampaign", source}} {
		if _, _, err := replayModule(root, args); err == nil || errors.Is(err, errDivergence) {
			t.Fatalf("unexpected success %v %v", args, err)
		}
	}
	// A real failed verify saves the first failing trace automatically.
	if _, msg, err := verifyModule(root, nil, false, nil); err == nil || !strings.Contains(msg, "n   model 1   code 2") || !strings.Contains(msg, "Run these steps again: vergo replay -target counter -test TestCounter") {
		t.Fatalf("missing timeline or replay command in failed verification: %v %s", err, msg)
	}
	files, err := filepath.Glob(".vergo/failures/mbt-*.itf.json")
	if err != nil || len(files) != 1 {
		t.Fatalf("saved failures %v %v", files, err)
	}
	original := readModuleFile(t, root, files[0])
	got, human, err := dispatchModule("shrink", []string{files[0], "-target", "counter", "-budget", "16"}, nil)
	if !errors.Is(err, errDivergence) {
		t.Fatalf("shrink %v %v %s", got, err, human)
	}
	report := got.(conformance.ReplayResult)
	if report.Attempts == 0 || report.ReducedSteps != 1 || report.Artifact == "" || report.Executed != 3 || report.Steps != 4 {
		t.Fatalf("bad reduction %+v", report)
	}
	if len(report.Timeline) != 4 || report.Timeline[3].Action != "inc" || !report.Timeline[3].Mismatch || report.ReplayCommand != "vergo replay -target counter -test TestCounter "+report.Artifact || !strings.Contains(human, report.ReplayCommand) || !strings.Contains(human, "1  inc()  n = 1   <-- they differ here") || !strings.Contains(human, "Shortened 4 steps to these 1.") {
		t.Fatalf("bad shrink timeline %+v\n%s", report, human)
	}
	if readModuleFile(t, root, files[0]) != original {
		t.Fatal("changed original failure")
	}
	tr, err := itf.ReadFile(report.Artifact)
	if err != nil || len(tr.States) != 2 || tr.States[1].Action != "inc" {
		t.Fatalf("bad saved ITF %v %v", tr, err)
	}
	args := []string{"-target", "counter", report.Artifact}
	if _, _, err := replayModule(root, args); !errors.Is(err, errDivergence) {
		t.Fatalf("failed to reproduce: %v", err)
	}
	// A change of projection invalidates even a replay that happens to
	// compare the same fields in this particular model.
	writeModuleFile(t, root, "counter_test.go", strings.Replace(brokenCampaign, "Spec:", `Observe:[]string{"n"},Spec:`, 1))
	if _, _, err := replayModule(root, args); err == nil || !strings.Contains(err.Error(), "Observe") {
		t.Fatalf("projection drift: %v", err)
	}
	// Fail twice on the same field, with a different actual value. A reducer
	// must reject this unstable reproducer before generating candidates.
	unstable := strings.Replace(brokenCampaign, "type driver", "var calls int\ntype driver", 1)
	writeModuleFile(t, root, "counter_test.go", strings.Replace(unstable, "d.n+=2", "calls++; d.n+=1+calls", 1))
	if _, _, err := dispatchModule("shrink", args, nil); err == nil || !strings.Contains(err.Error(), "did not reproduce") {
		t.Fatalf("unstable reproducer: %v", err)
	}
	// A repaired implementation passes diagnostic replay but creates no new
	// receipts or conformance artifacts.
	t.Setenv(conformance.EnvArtifactDir, t.TempDir())
	writeModuleFile(t, root, "counter_test.go", strings.Replace(brokenCampaign, "d.n+=2", "d.n++", 1))
	got, _, err = replayModule(root, args)
	if err != nil || got.(conformance.ReplayResult).Status != "passed" || got.(conformance.ReplayResult).Timeline != nil || got.(conformance.ReplayResult).ReplayCommand != "" {
		t.Fatalf("fixed replay %v %v", got, err)
	}
	if entries, err := os.ReadDir(os.Getenv(conformance.EnvArtifactDir)); err != nil || len(entries) != 0 {
		t.Fatalf("unexpected evidence %v %v", entries, err)
	}
	writeModuleFile(t, root, "counter.qnt", "module counter {}")
	if _, _, err := replayModule(root, args); err == nil || !strings.Contains(err.Error(), "another version of") {
		t.Fatalf("model drift: %v", err)
	}
}

const repeatedKey = `package keys
import (
 "context"
 "testing"
 "github.com/nickethier/vergo/pkg/mbt"
 "github.com/nickethier/vergo/pkg/itf"
)
type driver struct { sum int; seen map[int]bool }
func (d *driver) Reset(context.Context)error{d.seen=map[int]bool{};return nil}
func (d *driver) Close()error{return nil}
func (d *driver) Step(_ context.Context, action string, picks itf.Picks) error {
 if action!="use" {return nil}
 r:=picks.Reader(); key:=r.Int("key")
 if d.seen[key] { FAIL }
 d.seen[key]=true
 d.sum+=key
 return r.Err()
}
func (d *driver) Snapshot(context.Context)(map[string]int,error){return map[string]int{"sum":d.sum},nil}
func TestKeys(t *testing.T){
 mbt.Run(t,mbt.Config[map[string]int]{
   Spec:"keys.qnt",Module:"keys",Invariant:"safe",Seed:"1",Traces:1,MaxSteps:25,Observe:[]string{"sum"},
   NewDriver:func()mbt.Driver[map[string]int]{return &driver{}},
 })
}
`

// A shorter run is found by leaving steps out, also if it fails with other
// values, and if the code panics.
func TestShrinkLeavesStepsOut(t *testing.T) {
	requireQuint(t)
	root := newMultiEngineModule(t)
	writeModuleFile(t, root, "vergo.yaml", `version: 1
targets:
  - name: keys
    engine: go-conformance
    package: .
    race: false
    tests: [TestKeys]
`)
	writeModuleFile(t, root, "keys.qnt", `module keys {
 var sum: int
 var pauses: int
 action init = all { sum' = 0, pauses' = 0 }
 action use(key) = all { sum' = sum + key, pauses' = pauses }
 action pause = all { sum' = sum, pauses' = pauses + 1 }
 action step = any { { nondet key = 1.to(30).oneOf() use(key) }, pause }
 val safe = sum >= 0
}`)
	for name, tc := range map[string]struct{ code, want string }{
		"other values": {"d.sum++", "they differ here"},
		"panic":        {`panic("seen before")`, "panic: seen before"},
	} {
		t.Run(name, func(t *testing.T) {
			if err := os.RemoveAll(filepath.Join(root, ".vergo", "failures")); err != nil {
				t.Fatal(err)
			}
			writeModuleFile(t, root, "keys_test.go", strings.Replace(repeatedKey, "FAIL", tc.code, 1))
			if _, _, err := verifyModule(root, nil, false, nil); err == nil {
				t.Fatal("verify passed")
			}
			files, err := filepath.Glob(filepath.Join(root, ".vergo", "failures", "mbt-*.itf.json"))
			if err != nil || len(files) != 1 {
				t.Fatalf("saved failures %v %v", files, err)
			}
			got, human, err := dispatchModule("shrink", []string{files[0], "-target", "keys"}, nil)
			if !errors.Is(err, errDivergence) {
				t.Fatalf("shrink: %v %s", err, human)
			}
			r := got.(conformance.ReplayResult)
			if r.ReducedSteps != 2 || r.Steps < 5 || len(r.ReducedTimeline) != 3 || !strings.Contains(human, tc.want) {
				t.Fatalf("got %d steps from %d\n%s", r.ReducedSteps, r.Steps, human)
			}
		})
	}
}
