import Contract
open Machine

theorem proved : Contract := by
  intro q e
  cases e with
  | on_Reset => rfl
  | on_Take n =>
    simp only [dispatch, T_Take.implementation]
    split <;> simp_all
