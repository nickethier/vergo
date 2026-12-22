package main

import (
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

func leanCheck(t *testing.T, platform string, e engineResult) verificationCheck {
	t.Helper()
	e.Action, e.Status = "check", "model_proved"
	data, err := json.Marshal(e)
	if err != nil {
		t.Fatal(err)
	}
	c := verificationCheck{
		Target: "take", Platform: platform, Engine: "lean", Function: "Quota.Take", Contract: "Take.lean", Proof: "TakeProof.lean",
		Status: "model_proved", Property: "model_proved", Freshness: "fresh", Completed: true, Rerun: "vergo verify take", Report: data,
	}
	c.annotate()
	return c
}

func TestVerificationText(t *testing.T) {
	pass := engineResult{ModelAssumptions: map[string]string{core.MapOrderKey: core.MapOrderAssumption}}
	a, b := leanCheck(t, "linux/amd64", pass), leanCheck(t, "linux/386", pass)
	text := verificationText(verificationReport{Checks: []verificationCheck{a, b}}, false)
	if strings.Count(text, "✓ take: Quota.Take follows its rule") != 1 || strings.Contains(text, "linux/") ||
		strings.Count(text, core.MapOrderAssumption) != 1 || !strings.Contains(text, "1 of 1 target passed.") ||
		!strings.Contains(text, "does not cover callers, concurrency, or whether the rule itself is right") {
		t.Fatalf("platforms that agree:\n%s", text)
	}

	b.Report, _ = json.Marshal(engineResult{Action: "check", Diagnostics: []check.Diagnostic{{
		Module: "Proof", File: "Proof.lean", Line: 9, Column: 2, Severity: "error", Message: "unsolved goals\nn : Nat\n⊢ n = 5",
		Goals:  []check.LeanGoal{{Hypotheses: []string{"n : Nat"}, Goal: "n = 5"}},
		Source: &check.Position{File: "TakeProof.lean", Line: 4, Column: 2},
	}}})
	b.fail("proof_error", "Lean module Proof failed", "fresh")
	b.Warnings, b.Assumptions = nil, nil
	b.annotate()
	text = verificationText(verificationReport{Checks: []verificationCheck{a, b}}, false)
	for _, want := range []string{
		"✓ take: Quota.Take follows its rule for every input the rule covers [linux/amd64]\n",
		"✗ take: the proof does not go through yet [linux/386]\n", "does not show that Quota.Take is wrong",
		"TakeProof.lean:4:3: unsolved goals\n  Lean still needs a proof of:\n    n : Nat\n    ⊢ n = 5\n",
		"Next: edit TakeProof.lean, then run vergo verify take", "0 of 1 target passed.",
	} {
		if !strings.Contains(text, want) {
			t.Errorf("missing %q in\n%s", want, text)
		}
	}

	brief := verificationReport{Checks: []verificationCheck{b}}.brief()
	if c := brief.Checks[0]; c.Report != nil || c.Inputs != nil || len(c.Diagnostics) != 1 || b.Report == nil {
		t.Fatalf("brief report: %+v", c)
	}

	b.fail("stale_receipt", "recorded inputs differ", "stale")
	b.Diagnostics = nil
	text = verificationText(verificationReport{Checks: []verificationCheck{b}}, true)
	if !strings.Contains(text, "changed since the last check\n  Next: vergo verify take") || !strings.Contains(text, "recorded results") {
		t.Fatal(text)
	}
}

func TestPartialModelNote(t *testing.T) {
	c := leanCheck(t, "linux/amd64", engineResult{Interfaces: &renderedInterfaces{Functions: []core.RenderInterface{{Function: "Wrap", MayReject: true}}}})
	if text := verificationText(verificationReport{Checks: []verificationCheck{c}}, false); strings.Count(text, "partial model") != 1 {
		t.Fatal(text)
	}
}

func TestAuthoredPosition(t *testing.T) {
	const module = "import Contract\n\n-- lead\ntheorem proved : Contract := by\n  omega\n"
	for _, tc := range []struct {
		name, src, at, want string
	}{
		{"module", module, "omega", "omega"},
		{"tactics", "intro n\nconstructor\n· rfl\n· omega", "· omega", "· omega"},
		{"leading blank", "\n\nintro n\nomega", "omega", "omega"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			gen := proofSource(tc.src, "")
			line, column := position(t, gen, tc.at)
			gotLine, gotColumn, ok := authoredPosition(tc.src, gen, line, column)
			wantLine, wantColumn := position(t, tc.src, tc.want)
			if !ok || gotLine != wantLine || gotColumn != wantColumn {
				t.Fatalf("got %d:%d %t, want %d:%d\n%s", gotLine, gotColumn, ok, wantLine, wantColumn, gen)
			}
			// Added lines have no position in the author's file.
			if _, _, ok := authoredPosition(tc.src, gen, 1, 0); ok {
				t.Error("mapped a generated import")
			}
		})
	}
	if _, _, ok := authoredPosition("omega", "something else", 1, 0); ok {
		t.Error("mapped unrelated text")
	}
}

func position(t *testing.T, text, find string) (line, column int) {
	t.Helper()
	i := strings.Index(text, find)
	if i < 0 {
		t.Fatalf("missing %q in %s", find, text)
	}
	return strings.Count(text[:i], "\n") + 1, i - strings.LastIndexByte(text[:i], '\n') - 1
}

// One module covers a rule that constrains the code, two that do not, and a
// proof that fails, through both output forms and the stored receipts.
func TestVerifyOutput(t *testing.T) {
	requireLeanForVerify(t)
	root := t.TempDir()
	files := map[string]string{
		"go.mod":  "module example.com/shop\n\ngo 1.26\n",
		"shop.go": "package shop\n\nfunc CanRefund(paid, refunded, req uint64) bool { return refunded+req <= paid }\n",
	}
	yaml := "version: 1\nplatforms: [linux/amd64]\ntargets:\n"
	for name, rule := range map[string][2]string{
		"real":    {"∀ paid refunded req, implementation paid refunded req = true → (refunded + req) % 18446744073709551616 ≤ paid", "unfold Contract implementation; intro paid refunded req h; simpa using h"},
		"ignores": {"True", "trivial"},
		"always":  {"∀ a b c, implementation a b c = implementation a b c", "intro a b c; rfl"},
		"broken":  {"∀ a b c, implementation a b c = true", "intro paid refunded req\n  skip\n  exact rfl"},
	} {
		files[name+".lean"] = "import Model\n\ndef Contract : Prop :=\n  " + rule[0] + "\n"
		files[name+"Proof.lean"] = "import Contract\n\ntheorem proved : Contract := by\n  " + rule[1] + "\n"
		yaml += "  - name: " + name + "\n    package: .\n    func: CanRefund\n    contract: " + name + ".lean\n    proof: " + name + "Proof.lean\n"
	}
	files["vergo.yaml"] = yaml
	for name, text := range files {
		if err := os.WriteFile(filepath.Join(root, name), []byte(text), 0600); err != nil {
			t.Fatal(err)
		}
	}
	t.Setenv("GOWORK", "off")
	t.Chdir(root)
	for _, command := range []string{"verify", "status"} {
		var out bytes.Buffer
		if err := run([]string{command, "--json"}, &out); err == nil {
			t.Fatal("a failed proof passed")
		}
		if out.Len() > 6000 || strings.Contains(out.String(), `"report"`) || strings.Contains(out.String(), `"inputs"`) {
			t.Errorf("%s: compact JSON has %d bytes: %s", command, out.Len(), out.String())
		}
		var response struct{ Result verificationReport }
		if err := json.Unmarshal(out.Bytes(), &response); err != nil {
			t.Fatal(err)
		}
		warnings := map[string]string{"ignores": "rule_ignores_code", "always": "rule_always_true"}
		for _, c := range response.Result.Checks {
			if c.Target == "broken" {
				if c.passes() || len(c.Diagnostics) == 0 || c.Diagnostics[0].File != "brokenProof.lean" || c.Diagnostics[0].Line != 6 || c.Diagnostics[0].Column != 2 {
					t.Errorf("%s: %+v", command, c)
				}
				continue
			}
			want := warnings[c.Target]
			if !c.passes() || (want == "") != (len(c.Warnings) == 0) || want != "" && c.Warnings[0].Code != want {
				t.Errorf("%s %s: %s %s %+v", command, c.Target, c.Status, c.Error, c.Warnings)
			}
		}
	}
	var text bytes.Buffer
	if err := run([]string{"status"}, &text); err == nil || strings.Count(text.String(), "⚠ This rule") != 2 || !strings.Contains(text.String(), "3 of 4 targets passed, 2 with a warning.") || !strings.Contains(text.String(), "brokenProof.lean:6:3") {
		t.Fatalf("%v\n%s", err, text.String())
	}
	full, err := runVerificationJSON(t, "status", "real")
	if err != nil || full.Checks[0].Report == nil || full.Checks[0].Inputs == nil {
		t.Fatalf("full status: %v %+v", err, full)
	}
}
