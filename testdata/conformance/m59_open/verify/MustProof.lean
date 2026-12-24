import Contract

theorem proved : Contract := by
  intro balance
  simp only [implementation, Callee0.implementation, Callee0.Callee0.implementation]
  grind
