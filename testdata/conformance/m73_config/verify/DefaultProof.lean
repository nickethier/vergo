import Contract

theorem proved : Contract := by
  intro c n
  simp only [implementation, Callee0.implementation]
  grind
