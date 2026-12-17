package main

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

// Change a real receipt while leaving its input fingerprint intact.
func rejectReceiptEdit(t *testing.T, c verificationCheck, edit func(map[string]json.RawMessage)) {
	t.Helper()
	saved, err := os.ReadFile(c.Receipt)
	if err != nil {
		t.Fatal(err)
	}
	defer writeVerifyFixture(t, c.Receipt, string(saved))
	var receipt verificationReceipt
	if err := json.Unmarshal(saved, &receipt); err != nil {
		t.Fatal(err)
	}
	var fields map[string]json.RawMessage
	if err := json.Unmarshal(receipt.Check.Report, &fields); err != nil {
		t.Fatal(err)
	}
	edit(fields)
	receipt.Check.Report, err = json.Marshal(fields)
	if err != nil {
		t.Fatal(err)
	}
	data, err := json.Marshal(receipt)
	if err != nil {
		t.Fatal(err)
	}
	writeVerifyFixture(t, c.Receipt, string(data))
	status, err := runVerificationJSON(t, "status", c.Target)
	if err == nil || status.Failed != 1 || status.Checks[0].ErrorCode != "invalid_receipt" || !status.Checks[0].Recorded {
		t.Fatalf("expected a single invalid recorded result, got %+v (%v)", status.verificationCounts, err)
	}
}

func TestReplayMapOrderSourceRoles(t *testing.T) {
	requireLeanForVerify(t)
	dir := t.TempDir()
	copyDir(t, filepath.Join("..", "..", "testdata", "conformance", "m43_range"), dir)
	t.Chdir(dir)
	t.Setenv("GOWORK", "off")
	r, err := runVerificationJSON(t, "verify", "first")
	if err != nil || r.Passed != 2 {
		t.Fatalf("verify: %v", err)
	}
	status, err := runVerificationJSON(t, "status", "first")
	if err != nil || status.Passed != 2 || r.Checks[0].Recorded || !status.Checks[0].Recorded || !strings.Contains(verificationSummary(status, true), "recorded") {
		t.Fatalf("missing cache distinction: %v", err)
	}
	c := r.Checks[0]
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", strings.TrimPrefix(c.Platform, "linux/"))
	p, err := core.Load(dir, ".", "First")
	if err != nil {
		t.Fatal(err)
	}
	if !p.MapOrder {
		t.Fatal("expected synthetic order")
	}
	// This paired edit describes a valid ordinary Boolean program. Recompute
	// the rendering digest as well, so an internal consistency check passes.
	p.Version, p.MapOrder = 1, false
	roots := []*core.Program{p}
	model, plan, err := renderInterfaces(roots, "auto", false)
	if err != nil {
		t.Fatal(err)
	}
	changed := map[string]any{}
	if err := recordModel(changed, "", p, model); err != nil {
		t.Fatal(err)
	}
	ir := changed["ir_sha256"].(string)
	assumptions := core.ModelAssumptions(roots)
	var engine engineResult
	if err := json.Unmarshal(c.Report, &engine); err != nil {
		t.Fatal(err)
	}
	engine.Modules["Model"] = digest([]byte(model))
	sum, err := renderingDigest(plan, assumptions, ir, engine.Modules["Model"])
	if err != nil {
		t.Fatal(err)
	}
	changed["transition_sha256"], changed["ir_version"] = ir, p.Version
	changed["module_sha256"], changed["render_interfaces"] = engine.Modules, plan
	changed["render_interfaces_sha256"] = sum
	if len(assumptions) > 0 {
		changed["model_assumptions"] = assumptions
	}
	rejectReceiptEdit(t, c, func(fields map[string]json.RawMessage) {
		delete(fields, "model_assumptions")
		for k, v := range changed {
			data, err := json.Marshal(v)
			if err != nil {
				t.Fatal(err)
			}
			fields[k] = data
		}
		mutant := c
		mutant.Report, err = json.Marshal(fields)
		if err != nil || !mutant.hasProof() {
			t.Fatal("test must reach source replay with internally consistent evidence")
		}
	})
}
