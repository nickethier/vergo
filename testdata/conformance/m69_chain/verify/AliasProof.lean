import Contract

theorem proved : Contract := by
  intro n
  simp [implementation, Callee0.implementation, Callee1.implementation]
