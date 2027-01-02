// Package conformance defines the structured JSON artifact format emitted by
// pkg/mbt and pkg/trace when VERGO_CONFORMANCE_ARTIFACT_DIR is set.
//
// This package is not for use by other modules. It is here because both the
// vergo command and the library for model tests need it, and any release can
// change it without notice.
package conformance

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
)

// EnvArtifactDir selects a directory where pkg/mbt and pkg/trace write
// structured JSON artifacts during go test execution (used by vergo verify).
const EnvArtifactDir = "VERGO_CONFORMANCE_ARTIFACT_DIR"

// CoverageEntry records one scenario coverage gate outcome from an MBT run.
type CoverageEntry struct {
	Scope         string `json:"scope,omitempty"`
	Name          string `json:"name"`
	MinTraces     int    `json:"min_traces"`
	ReachedTraces int    `json:"reached_traces"`
	Passed        bool   `json:"passed"`
}

// EventRef identifies an event within a process incarnation.
type EventRef struct {
	Node string `json:"node"`
	Seq  int    `json:"seq"`
}

// CausalLimits records fixed exhaustive search budgets alongside the
// test-selected MaxOrders. TimeoutSeconds covers the shared Quint context.
type CausalLimits struct {
	MaxEvents       int `json:"max_events"`
	MaxDependencies int `json:"max_dependencies"`
	MaxEventBytes   int `json:"max_event_bytes"`
	MaxSourceBytes  int `json:"max_source_bytes"`
	BatchSize       int `json:"batch_size"`
	TimeoutSeconds  int `json:"timeout_seconds"`
}

// TraceTimeoutSeconds bounds the shared Quint context for each trace.
const TraceTimeoutSeconds = 600

// ExhaustiveLimits is shared by trace execution and receipt validation.
func ExhaustiveLimits() CausalLimits {
	return CausalLimits{
		MaxEvents: 64, MaxDependencies: 4096,
		MaxEventBytes: 1 << 20, MaxSourceBytes: 2 << 20,
		BatchSize: 128, TimeoutSeconds: TraceTimeoutSeconds,
	}
}

// Artifact summarizes one MBT or trace-validation test execution.
type Artifact struct {
	Witness         []EventRef             `json:"witness,omitempty"`
	CausalLimits    *CausalLimits          `json:"causal_limits,omitempty"`
	Sources         map[string]SavedSource `json:"saved_sources,omitempty"`
	Orders          int                    `json:"orders,omitempty"`
	MaxOrders       int                    `json:"max_orders,omitempty"`
	Exhausted       bool                   `json:"exhausted,omitempty"`
	CausalSHA256    string                 `json:"causal_sha256,omitempty"`
	AnnotatedTraces int                    `json:"annotated_traces,omitempty"`
	Method          string                 `json:"method,omitempty"`
	Module          string                 `json:"module,omitempty"`
	Invariant       string                 `json:"invariant,omitempty"`
	Observe         []string               `json:"observe,omitempty"`
	UntestedActions []string               `json:"untested_actions,omitempty"`
	MaxSamples      int                    `json:"max_samples,omitempty"`
	MaxSteps        int                    `json:"max_steps,omitempty"`
	GeneratedTraces int                    `json:"generated_traces,omitempty"`
	SavedTraces     int                    `json:"saved_traces,omitempty"`
	UniqueTraces    int                    `json:"unique_traces,omitempty"`
	Nodes           int                    `json:"nodes,omitempty"`
	MaxOverlap      int                    `json:"max_overlap,omitempty"`
	LongestTrace    int                    `json:"longest_trace,omitempty"` // Steps of the longest generated trace.
	SeedFixed       bool                   `json:"seed_fixed,omitempty"`    // The test sets the seed, so each run is the same.
	Failure         *Failure               `json:"failure,omitempty"`
	Timeline        []TimelineStep         `json:"timeline,omitempty"`
	FailurePath     string                 `json:"failure_path,omitempty"`
	RegressionsDir  string                 `json:"regressions_dir,omitempty"` // Where the generated steps that failed can be kept.
	Version         int                    `json:"version"`
	Kind            string                 `json:"kind"` // "mbt" or "trace"
	Test            string                 `json:"test"`
	Status          string                 `json:"status"` // "conformance_passed", "mismatch", "driver_error", "coverage_insufficient", "model_violation", "refuted"
	Spec            string                 `json:"spec,omitempty"`
	SpecSHA256      string                 `json:"spec_sha256,omitempty"`
	TraceDirs       map[string][]string    `json:"trace_dirs,omitempty"`
	TraceFiles      map[string]string      `json:"trace_files,omitempty"`
	GointVersion    string                 `json:"goint_version,omitempty"`
	Seed            string                 `json:"seed,omitempty"`
	TracesRun       int                    `json:"traces_run,omitempty"`
	PassedTraces    int                    `json:"passed_traces,omitempty"`
	FailedTraces    int                    `json:"failed_traces,omitempty"`
	Ops             int                    `json:"ops,omitempty"`
	Segments        int                    `json:"segments,omitempty"`
	Coverage        []CoverageEntry        `json:"coverage,omitempty"`
	DurationMS      int64                  `json:"duration_ms"`
	Error           string                 `json:"error,omitempty"`
}

// Emit writes a into VERGO_CONFORMANCE_ARTIFACT_DIR when that environment
// variable is set. When unset, Emit is a no-op.
func Emit(a Artifact) error {
	dir := strings.TrimSpace(os.Getenv(EnvArtifactDir))
	if dir == "" {
		return nil
	}
	return WriteFile(dir, a)
}

// WriteFile writes a to a unique JSON file inside dir.
func WriteFile(dir string, a Artifact) error {
	if a.Version == 0 {
		a.Version = 1
	}
	if a.Kind != "mbt" && a.Kind != "trace" {
		return fmt.Errorf("conformance: invalid artifact kind %q", a.Kind)
	}
	if a.Status == "" {
		return errors.New("conformance: artifact status is required")
	}
	if err := os.MkdirAll(dir, 0o700); err != nil {
		return fmt.Errorf("conformance: create artifact dir: %w", err)
	}
	raw, err := json.MarshalIndent(a, "", "  ")
	if err != nil {
		return fmt.Errorf("conformance: encode artifact: %w", err)
	}
	raw = append(raw, '\n')
	pattern := fmt.Sprintf("%s-%s-*.json", a.Kind, sanitizeName(a.Test))
	f, err := os.CreateTemp(dir, pattern)
	if err != nil {
		return fmt.Errorf("conformance: create artifact file: %w", err)
	}
	_, werr := f.Write(raw)
	if err := errors.Join(werr, f.Close()); err != nil {
		_ = os.Remove(f.Name())
		return fmt.Errorf("conformance: write artifact file: %w", err)
	}
	return nil
}

// ReadDir reads and validates all *.json artifact files in dir in deterministic order.
func ReadDir(dir string) ([]Artifact, error) {
	entries, err := os.ReadDir(dir)
	if err != nil {
		return nil, err
	}
	names := make([]string, 0, len(entries))
	for _, entry := range entries {
		if !strings.HasSuffix(entry.Name(), ".json") {
			continue
		}
		if !entry.Type().IsRegular() {
			return nil, fmt.Errorf("conformance: non-regular artifact entry %q", entry.Name())
		}
		names = append(names, entry.Name())
	}
	slices.Sort(names)
	artifacts := make([]Artifact, 0, len(names))
	for _, name := range names {
		data, err := os.ReadFile(filepath.Join(dir, name))
		if err != nil {
			return nil, err
		}
		var a Artifact
		if err := DecodeGenerated(data, &a); err != nil {
			return nil, fmt.Errorf("conformance: decode %s: %w", name, err)
		}
		if a.Version != 1 || (a.Kind != "mbt" && a.Kind != "trace") || a.Status == "" {
			return nil, fmt.Errorf("conformance: invalid artifact %s", name)
		}
		artifacts = append(artifacts, a)
	}
	return artifacts, nil
}

func sanitizeName(name string) string {
	var b strings.Builder
	for _, r := range name {
		switch {
		case r >= 'a' && r <= 'z', r >= 'A' && r <= 'Z', r >= '0' && r <= '9', r == '-', r == '_':
			b.WriteRune(r)
		default:
			b.WriteByte('_')
		}
	}
	if b.Len() == 0 {
		return "test"
	}
	return b.String()
}

// DecodeGenerated requires the exact JSON representation emitted by Vergo,
// allowing whitespace. A typed unmarshal alone silently merges duplicate and
// case-aliased keys. A reader of the original JSON could then see a different
// witness or verdict. Use this only for internal, machine-generated evidence.
func DecodeGenerated[T any](raw []byte, dst *T) error {
	var value T
	if err := json.Unmarshal(raw, &value); err != nil {
		return err
	}
	want, err := json.Marshal(value)
	if err != nil {
		return err
	}
	var compact bytes.Buffer
	if err := json.Compact(&compact, raw); err != nil {
		return err
	}
	if !bytes.Equal(compact.Bytes(), want) {
		return errors.New("unexpected evidence encoding or schema, regenerate with matching Vergo versions")
	}
	*dst = value
	return nil
}
