import Contract

theorem proved : Contract := by
  intro c n
  simp only [implementation]
  split <;> split <;> simp_all <;> bv_omega
