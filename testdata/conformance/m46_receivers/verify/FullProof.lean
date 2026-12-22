import Contract

theorem proved : Contract := by
  intro c
  simp only [implementation, Callee0.implementation]
  split <;> simp_all <;> bv_omega
