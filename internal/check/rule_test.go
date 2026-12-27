package check

import (
	"context"
	"errors"
	"os/exec"
	"slices"
	"strings"
	"testing"
	"time"
)

func TestRuleVerdict(t *testing.T) {
	for out, want := range map[string]RuleVerdict{
		"VergoRuleCheck.lean:98:0: info: vergo-rule: ignores_code\n": RuleIgnoresCode,
		"info: vergo-rule: always_true":                              RuleAlwaysTrue,
		"info: vergo-rule: depends_on_code":                          RuleDependsOnCode,
		"info: vergo-rule: surprise":                                 RuleUnknown,
		"error: maximum recursion depth":                             RuleUnknown,
		"":                                                           RuleUnknown,
	} {
		if got := ruleVerdict(out); got != want {
			t.Errorf("%q: got %s, want %s", out, got, want)
		}
	}
}

func TestInspectRule(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean 4.22.0 required")
	}
	const model = "structure GoRecords.Q where\n  used : Nat\ndef implementation (a b : Nat) : Bool := decide (a ≤ b)\n"
	for name, tc := range map[string]struct {
		rule, proof string
		want        RuleVerdict
	}{
		"true":          {"def Contract : Prop := True", "trivial", RuleIgnoresCode},
		"arithmetic":    {"def Contract : Prop := ∀ n : Nat, n ≤ n + 1", "intro n; omega", RuleIgnoresCode},
		"reflexive":     {"def Contract : Prop := ∀ a b, implementation a b = implementation a b", "intro a b; rfl", RuleAlwaysTrue},
		"contradiction": {"def Contract : Prop := ∀ a b : Nat, a < b → b < a → implementation a b = true", "intro a b h k; omega", RuleAlwaysTrue},
		"useful":        {"def Contract : Prop := ∀ a b, implementation a b = true → a ≤ b", "intro a b h; simpa [implementation] using h", RuleDependsOnCode},
		"through helper": {"def meets (a b : Nat) : Prop := implementation a b = true\ndef Contract : Prop := ∀ a, meets a a",
			"intro a; simp [Contract.meets, implementation]", RuleDependsOnCode},
	} {
		t.Run(name, func(t *testing.T) {
			ms := []Module{
				{"Model", model},
				{"Contract", "import Model\nnamespace Contract\n" + tc.rule + "\nend Contract\n"},
				{"Proof", "import Contract\ntheorem checked : Contract.Contract := by " + tc.proof + "\n"},
				{"Audit", "import Proof\n#print axioms checked\n"},
			}
			_, out, got, err := RunAndInspectRule(ms)
			if err != nil || got != tc.want {
				t.Fatalf("got %s, want %s: %v\n%s", got, tc.want, err, out)
			}
		})
	}
}

func TestFallback(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean 4.22.0 required")
	}
	after := "no quick proof"
	run := func(proof, library, fallback string) (asked bool, output string, err error) {
		_, output, _, err = RunAndInspectGoRule(t.Context(), []Module{
			{"Contract", "def implementation (n : Nat) : Bool := decide (n ≤ n + 1)\ndef Contract.Contract : Prop := ∀ n, implementation n = true\n"},
			{"Proof", "import Contract\ntheorem proved : Contract.Contract := by " + proof},
			{"Audit", "import Proof\ntheorem checked : Contract.Contract := proved\n#print axioms checked\n"},
		}, GoRuleOptions{Fallback: &Fallback{
			After:  after,
			Module: Module{"Proof", "import Contract\nimport Library\ntheorem proved : Contract.Contract := " + fallback},
			Library: func() (Compiled, error) {
				asked = true
				base, err := Compile(Module{"Base", "theorem base (n : Nat) : n ≤ n + 1 := by omega\n"})
				if err != nil {
					return base, err
				}
				return Compile(Module{"Library", library}, base)
			},
		}})
		return asked, output, err
	}
	const good = "intro n; simp [implementation]"
	const lemma = "import Base\ntheorem le_next (n : Nat) : n ≤ n + 1 := base n\n"
	const use = "fun n => by simp only [implementation, le_next, decide_true]"
	for name, tc := range map[string]struct {
		proof, library, fallback string
		asked                    bool
		problem                  string
	}{
		"not needed":           {good, lemma, use, false, ""},
		"used":                 {"fail \"no quick proof\"", lemma, use, true, ""},
		"other error":          {"exact nonsense", lemma, use, false, "nonsense"},
		"fallback fails":       {"fail \"no quick proof\"", lemma, "fun n => rfl", true, "error"},
		"axiom in the library": {"fail \"no quick proof\"", "axiom le_next (n : Nat) : n ≤ n + 1\n", use, true, "le_next"},
	} {
		t.Run(name, func(t *testing.T) {
			asked, output, err := run(tc.proof, tc.library, tc.fallback)
			if asked != tc.asked || (err != nil) != (tc.problem != "") || err != nil && !strings.Contains(err.Error()+output, tc.problem) {
				t.Fatalf("asked for the library: %v, %v\n%s", asked, err, output)
			}
		})
	}
	after = ""
	if asked, output, err := run("exact nonsense", lemma, use); !asked || err != nil {
		t.Errorf("did not replace the proof at once: %v, %v\n%s", asked, err, output)
	}
	if _, err := Compile(Module{"Library", "theorem wrong : 1 = 2 := rfl\n"}); err == nil {
		t.Error("compiled a wrong library")
	}
}

func TestGoRuleLimit(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean 4.22.0 required")
	}
	var steps []string
	run := func(proof string, limit time.Duration) error {
		steps = nil
		_, _, _, err := RunAndInspectGoRule(t.Context(), []Module{
			{"Contract", "def implementation (n : Nat) : Bool := decide (n ≤ n + 1)\ndef Contract.Contract : Prop := ∀ n, implementation n = true\n"},
			{"Proof", "import Lean\nimport Contract\ntheorem proved : Contract.Contract := by " + proof},
			{"Audit", "import Proof\ntheorem checked : Contract.Contract := proved\n#print axioms checked\n"},
		}, GoRuleOptions{Limit: limit, Step: func(name string) { steps = append(steps, name) }})
		return err
	}
	const good = "intro n; simp [implementation]"
	if err := run(good, time.Minute); err != nil || !slices.Equal(steps, []string{"Contract", "Proof", "Audit"}) {
		t.Errorf("%v %v", steps, err)
	}
	start := time.Now()
	if err := run("run_tac (IO.sleep 60000 : IO Unit)\n  "+good, 5*time.Second); !errors.Is(err, context.DeadlineExceeded) || !slices.Equal(steps, []string{"Contract", "Proof"}) {
		t.Errorf("%v %v", steps, err)
	}
	if d := time.Since(start); d > 30*time.Second {
		t.Errorf("stopped after %s", d)
	}
}

// All rules share the library, so none of them pays for it.
func TestGoRuleLimitWithoutLibrary(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean 4.22.0 required")
	}
	const wait = 5 * time.Second
	var spent time.Duration
	start := time.Now()
	_, output, _, err := RunAndInspectGoRule(t.Context(), []Module{
		{"Contract", "def implementation (n : Nat) : Bool := decide (n ≤ n + 1)\ndef Contract.Contract : Prop := ∀ n, implementation n = true\n"},
		{"Proof", ""},
		{"Audit", "import Proof\ntheorem checked : Contract.Contract := proved\n#print axioms checked\n"},
	}, GoRuleOptions{Limit: time.Minute, Spent: &spent, Fallback: &Fallback{
		Module: Module{"Proof", "import Contract\nimport Library\ntheorem proved : Contract.Contract := fact\n"},
		Library: func() (Compiled, error) {
			time.Sleep(wait)
			return Compile(Module{"Library", "theorem fact (n : Nat) : decide (n ≤ n + 1) = true := by simp\n"})
		},
	}})
	if err != nil {
		t.Fatal(err, output)
	}
	if spent <= 0 || time.Since(start)-spent < wait {
		t.Errorf("%s of %s count as time for the rule", spent, time.Since(start))
	}
}
