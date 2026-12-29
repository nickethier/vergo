import Contract

theorem proved : Contract := by
  intro xs
  simp [implementation, Callee0.implementation, Callee1.implementation]
