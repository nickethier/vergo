package core

import "fmt"

// Prove stability once for the interpreter and transfer it through the
// arbitrary-budget agreement theorem. This does not assert termination.
// unfoldsCalls reports whether the proofs about p must not evaluate its entry,
// which calls a function.
func (v *view) unfoldsCalls() bool { return v.p.genericLoop() && len(v.calls) != 0 && !v.p.Recursive }

func (v *view) renderFuelLaw() string {
	stable := `simp only [implementation_eq_interpreted, interpreted, drive] at h ⊢
  split <;> simp_all [drive_stable]`
	if v.unfoldsCalls() {
		stable = `simp only [implementation_eq_interpreted] at h ⊢
  unfold interpreted drive at h ⊢
  generalize edge (Vergo.eval (` + app("start", v.names) + `)) = e at h ⊢
  cases e with
  | inl s => exact drive_stable _ _ _ _ s h
  | inr => rfl`
	}
	return fmt.Sprintf(`
private theorem drive_stable {σ : Type} (tick : σ → Vergo.Code Step)
    (finish : Step → Sum σ Step) (fuel extra : Nat) (%[3]s : σ)
    (h : Vergo.drive tick finish .exhausted fuel %[3]s ≠ .exhausted) :
    Vergo.drive tick finish .exhausted (fuel + extra) %[3]s =
    Vergo.drive tick finish .exhausted fuel %[3]s := by
  induction fuel generalizing %[3]s with
  | zero => exact False.elim (h rfl)
  | succ f ih =>
    rw [Nat.succ_add, Vergo.drive, Vergo.drive]
    rw [Vergo.drive] at h
    split <;> simp_all

theorem implementation_stable%[1]s (fuel extra : Nat)
    (h : %[2]s fuel ≠ .exhausted) :
    %[2]s (fuel + extra) = %[2]s fuel := by
  %[4]s
`, v.bind, app("implementation", v.names), v.loopState(), stable)
}
