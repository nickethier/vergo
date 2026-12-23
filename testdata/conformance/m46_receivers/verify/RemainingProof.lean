import Contract

theorem proved : Contract := by
  intro c
  simp only [implementation]
  split <;> simp_all <;> bv_omega
