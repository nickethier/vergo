package mbt

import (
	"encoding/json"
	"os"
	"path/filepath"
	"reflect"
	"testing"

	"github.com/nickethier/vergo/pkg/internal/conformance"
	"github.com/nickethier/vergo/pkg/itf"
)

func TestCampaignInspection(t *testing.T) {
	t.Chdir(t.TempDir())
	t.Setenv(conformance.EnvArtifactDir, "")
	t.Setenv("VERGO_QUINT_BIN", "must-not-run")
	dir := t.TempDir()
	t.Setenv(conformance.ReplayEnv, dir)
	if err := os.WriteFile("spec.qnt", []byte("module counter {}"), 0600); err != nil {
		t.Fatal(err)
	}
	// The saved directory need not exist before the first promotion.
	cfg := Config[int]{
		Spec: "spec.qnt", Module: "counter", Invariant: "safe",
		RegressionsDir: "saved", MaxSamples: 3, Seed: "42", Observe: []string{"x"},
		NewDriver: func() Driver[int] { panic("constructed a driver during inspection") },
	}
	gate := CoverageGate{MinTraces: 2, Pred: func(*itf.Trace) bool { panic("evaluated a gate during inspection") }}
	cfg.Require = map[string]CoverageGate{"retry": gate, "history": gate.In(Saved), "unique": gate.In(Unique)}
	t.Run("inspect", func(t *testing.T) {
		req := conformance.ReplayRequest{Test: t.Name(), Target: "counter-go", Inspect: true, Campaign: true}
		raw, err := json.Marshal(req)
		if err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, "request.json"), raw, 0600); err != nil {
			t.Fatal(err)
		}
		Run(t, cfg)
		t.Fatal("inspection continued into campaign assertions")
	})
	raw, err := os.ReadFile(filepath.Join(dir, "result.json"))
	if err != nil {
		t.Fatal(err)
	}
	var got conformance.ReplayResult
	if err := json.Unmarshal(raw, &got); err != nil {
		t.Fatal(err)
	}
	want := &conformance.CampaignPlan{
		Spec: "spec.qnt", Module: "counter", Invariant: "safe",
		RegressionsDir: "saved", Traces: 50, MaxSamples: 50, MaxSteps: 25, Seed: "42",
		Synctest: true, Observe: []string{"x"},
		Gates: []conformance.GatePlan{
			{Name: "history", Scope: "saved", MinTraces: 2},
			{Name: "retry", Scope: "generated", MinTraces: 2},
			{Name: "unique", Scope: "unique", MinTraces: 2},
		},
	}
	if got.Status != "inspected" || got.SpecSHA256 == "" || got.Artifact != "" || !reflect.DeepEqual(got.Campaign, want) {
		t.Fatalf("unexpected inspection: %s", raw)
	}
}

func TestSavedInspection(t *testing.T) {
	cfg := Config[int]{
		TracesDir: "cases", DisableSynctest: true, AllowZeroSteps: true,
		NewDriver: func() Driver[int] { panic("unexpected driver") },
		Require:   map[string]CoverageGate{"first": {MinTraces: 1, Pred: func(*itf.Trace) bool { return true }}},
	}
	req := conformance.ReplayRequest{Inspect: true, Campaign: true}
	got, err := diagnoseTrace(t, cfg, req)
	want := &conformance.CampaignPlan{
		TracesDir: "cases", AllowZeroSteps: true, Observe: []string{},
		Gates: []conformance.GatePlan{{Name: "first", Scope: "all", MinTraces: 1}},
	}
	if err != nil || !reflect.DeepEqual(got.Campaign, want) {
		t.Fatalf("saved inspection: %+v, %v", got.Campaign, err)
	}
	cfg.MaxSteps = 2
	if _, err := diagnoseTrace(t, cfg, req); err == nil {
		t.Fatal("accepted invalid saved campaign")
	}
	// Promotion inspects only the binding and directories.
	got, err = diagnoseTrace(t, cfg, conformance.ReplayRequest{Inspect: true})
	if err != nil || got.Status != "inspected" || got.Campaign != nil || got.TracesDir != "cases" {
		t.Fatalf("promotion inspection: %+v, %v", got, err)
	}
	for _, bad := range []conformance.ReplayRequest{
		{Campaign: true},
		{Inspect: true, Trace: []byte("{}")},
		{Inspect: true, Budget: 1},
	} {
		if _, err := diagnoseTrace(t, cfg, bad); err == nil {
			t.Fatalf("accepted mixed request %+v", bad)
		}
	}
}
