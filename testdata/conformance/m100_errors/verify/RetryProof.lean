import Contract

theorem proved : Contract := by
  intro err
  simp only [implementation, Callee0.implementation, Callee1.implementation]
  constructor <;> intro kind
  · have : err.f_Kind = 0 ∨ err.f_Kind = 1 ∨ err.f_Kind = 2 := by bv_omega
    rcases this with h | h | h <;> simp [h]
  · have : ¬ err.f_Kind = 0 ∧ ¬ err.f_Kind = 1 ∧ ¬ err.f_Kind = 2 := by bv_omega
    simp only [this, kind]
    cases err.f_Is_ErrGone <;> simp
