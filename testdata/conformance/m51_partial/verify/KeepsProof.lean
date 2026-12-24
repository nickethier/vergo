import Contract

theorem proved : Contract := by
  intro max used n
  simp only [implementation, Callee0.implementation]
  grind
