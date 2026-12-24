import Contract

theorem proved : Contract := by
  intro balance
  simp only [implementation, Callee0.implementation]
  grind
