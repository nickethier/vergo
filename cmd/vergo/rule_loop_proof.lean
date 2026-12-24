import Contract
import RuleLoop
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VergoLoop

/-- One pass of the loop is good if it goes on with the facts `I` still true and
`m` smaller, or returns true. -/
def Good INPUTS (I : TYPES → Prop) (m : TYPES → Nat) STATE : Step → Prop
  | .next AFTER => I AFTER ∧ m AFTER < m BEFORE
  | .done r => r = true
  | _ => False

theorem finishes INPUTS (I : TYPES → Prop) (m : TYPES → Nat)
    (pass : ∀ BEFORE, I BEFORE → Good XS I m BEFORE (step XS BEFORE)) :
    ∀ BEFORE, I BEFORE → ∃ f, run XS f BEFORE = .done true := by
  suffices h : ∀ k BEFORE, m BEFORE < k → I BEFORE → ∃ f, run XS f BEFORE = .done true from
    fun BLANKS => h _ BLANKS (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro BEFORE hk hs
    have h := pass BEFORE hs
    cases e : step XS BEFORE <;> simp only [e, Good] at h
    next => obtain ⟨f, hf⟩ := ih BLANKS (by omega) h.1; exact ⟨f + 1, by simp only [run, e, hf]⟩
    next => exact ⟨1, by simp only [run, e, h]⟩

end VergoLoop

set_option hygiene false in
/-- Follow a loop that a constant ends after fewer than `passes` passes, such as
one over a fixed package variable. It needs no facts about the loop. -/
macro "unroll " passes:num : tactic => `(tactic| (
  refine ⟨$passes, ?_⟩
  iterate $passes all_goals (try (
    rw [run]
    simp only [step]
    simp (config := { decide := true }) only [Int.reduceAdd, Int.reduceNeg, BitVec.toInt_ofInt, Int.reduceBmod,
      Nat.reducePow, ↓reduceIte]
    repeat' split_if
    all_goals try simp only []))
  all_goals try subst_vars
  all_goals first | rfl | (settle; done) | (simp_all; done) | (grind; done)))

-- Each part of the search has a smaller limit of its own.
set_option maxHeartbeats 4000000

theorem proved : Contract := by
  unfold Contract
  intros
  simp only [UNFOLD]
  repeat' split_if
  all_goals first
    | (refine ⟨0, ?_⟩; settle; done)
    | (exfalso; omega)
UNROLL    | loop_rule SLOTS DEFINITIONS
    | loop_rule hard SLOTS DEFINITIONS
    | fail "vergo: no automatic proof"
