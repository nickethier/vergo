import Contract

theorem proved : Contract := by
  intro s
  simp only [implementation, Callee0.implementation]
  grind
