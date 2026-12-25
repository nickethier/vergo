import Contract

theorem proved : Contract := by
  intro a b
  simp [implementation, Callee0.implementation, Callee1.implementation]
