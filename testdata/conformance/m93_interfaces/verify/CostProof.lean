import Contract

theorem proved : Contract := by
  intro m
  simp only [implementation]
  constructor
  · intro kind some
    simp [kind, some]
  · intro kind
    have : ¬ m.f_Body.f_Kind = 1 ∧ ¬ m.f_Body.f_Kind = 2 ∧ ¬ m.f_Body.f_Kind = 3 := by bv_omega
    rw [if_neg this.1, if_neg this.2.1, if_neg this.2.2]
