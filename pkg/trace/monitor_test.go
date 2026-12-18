package trace

import (
	"crypto/sha256"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/conformance"
	"github.com/nickethier/vergo/internal/quint"
)

func TestCausalOrder(t *testing.T) {
	want := []CausalEvent{
		{Node: "z", Seq: 1, Send: "lost"},
		{Node: "z", Seq: 2, Send: "m"},
		{Node: "a", Seq: 1, Receive: "m", Send: "reply"},
		{Node: "a", Seq: 2, Receive: "m"},
		{Node: "z", Seq: 3, Receive: "reply"},
	}
	input := slices.Clone(want)
	slices.Reverse(input)
	got, err := CausalOrder(input)
	if err != nil || !slices.Equal(got, want) {
		t.Fatalf("order = %v, %v", got, err)
	}
	if input[0] != want[len(want)-1] {
		t.Fatal("mutated input")
	}
}

func TestMalformedCausalLog(t *testing.T) {
	for name, log := range map[string][]CausalEvent{
		"empty":          nil,
		"missing node":   {{Seq: 1}},
		"zero":           {{Node: "a"}},
		"gap":            {{Node: "a", Seq: 1}, {Node: "a", Seq: 3}},
		"duplicate":      {{Node: "a", Seq: 1}, {Node: "a", Seq: 1}},
		"duplicate send": {{Node: "a", Seq: 1, Send: "m"}, {Node: "b", Seq: 1, Send: "m"}},
		"orphan":         {{Node: "a", Seq: 1, Receive: "m"}},
		"cycle":          {{Node: "a", Seq: 1, Receive: "m", Send: "r"}, {Node: "b", Seq: 1, Send: "m", Receive: "r"}},
		"backward":       {{Node: "a", Seq: 1, Receive: "m"}, {Node: "a", Seq: 2, Send: "m"}},
	} {
		r, err := executeMonitor(t, nil, log, MonitorConfig{})
		if err == nil || r.Status != StatusError {
			t.Errorf("%s accepted: %+v", name, r)
		}
	}
}

func TestMonitorRejectsAmbiguousSpec(t *testing.T) {
	log := []CausalEvent{{Node: "a", Seq: 1, Event: Event{Tag: "Issue"}}}
	_, err := executeMonitor(t, nil, log, MonitorConfig{Spec: "testdata/credits"})
	if err == nil || !strings.Contains(err.Error(), ".qnt") {
		t.Fatalf("expected explicit .qnt requirement, got %v", err)
	}
}

func TestMonitorRequiresCompletedFold(t *testing.T) {
	for _, raw := range []string{
		"{}", `{"trace":[{"args":[]}]}`,
		`{"trace":[{"args":[{"value":"prefixes"},{"kind":"int","value":2}]}]}`,
	} {
		if _, err := monitorCount(&quint.SimResult{Status: "simulated", RawJSON: []byte(raw)}, 2); err == nil {
			t.Errorf("accepted %s", raw)
		}
	}
}

func TestMonitor(t *testing.T) {
	dir := t.TempDir()
	t.Setenv(conformance.EnvArtifactDir, dir)
	cfg := MonitorConfig{Spec: "testdata/credits.qnt"}
	var events []CausalEvent
	for i := range 24 {
		id := fmt.Sprint(i)
		events = append(events,
			CausalEvent{Node: "a" + id, Seq: 1, Receive: id, Event: Event{Tag: "Redeem"}},
			CausalEvent{Node: "b" + id, Seq: 1, Send: id, Event: Event{Tag: "Issue"}},
		)
	}
	r := Monitor(t, events, cfg)
	artifacts, err := conformance.ReadDir(dir)
	if err != nil || len(artifacts) != 1 || artifacts[0].Ops != len(events) || artifacts[0].SpecSHA256 == "" || artifacts[0].SpecSHA256 != r.SpecSHA256 || artifacts[0].Status != StatusPassed {
		t.Fatalf("monitor artifact: %+v, %v", artifacts, err)
	}

	a := artifacts[0]
	if a.Method != MethodCausalMonitor || a.Module != "credits" || a.Nodes != 48 || a.MaxOverlap != 0 || a.Segments != 1 {
		t.Fatalf("causal monitor evidence: %+v", a)
	}

	// The fourth event restores balance. The unsafe third must still fail.
	broken := []CausalEvent{
		{Node: "a", Seq: 1, Receive: "m", Event: Event{Tag: "Redeem"}},
		{Node: "b", Seq: 1, Send: "m", Event: Event{Tag: "Issue"}},
		{Node: "a", Seq: 2, Receive: "m", Event: Event{Tag: "Redeem"}},
		{Node: "a", Seq: 3, Event: Event{Tag: "Issue"}},
	}
	r, err = ExecuteMonitor(t, broken, cfg)
	if err != nil || r.Status != StatusRefuted || !strings.Contains(r.Diagnosis, "a[2] Redeem") {
		t.Fatalf("monitor failed to identify unsafe prefix: %+v, %v", r, err)
	}
}

func TestMonitorFileBindsOriginalBytes(t *testing.T) {
	dir := t.TempDir()
	t.Setenv(conformance.EnvArtifactDir, dir)
	path := filepath.Join(t.TempDir(), "credits.log")
	const content = "Issue\n"
	if err := os.WriteFile(path, []byte(content), 0o600); err != nil {
		t.Fatal(err)
	}
	MonitorFile(t, path, func(raw []byte) ([]CausalEvent, error) {
		tag := strings.TrimSpace(string(raw))
		clear(raw) // even a destructive decoder must bind the original bytes
		return []CausalEvent{{Node: "n", Seq: 1, Event: Event{Tag: tag}}}, nil
	}, MonitorConfig{Spec: "testdata/credits.qnt"})
	artifacts, err := conformance.ReadDir(dir)
	want := fmt.Sprintf("%x", sha256.Sum256([]byte(content)))
	if err != nil || len(artifacts) != 1 || artifacts[0].TraceFiles[path] != want {
		t.Fatalf("saved monitor artifact: %+v, %v", artifacts, err)
	}
}
