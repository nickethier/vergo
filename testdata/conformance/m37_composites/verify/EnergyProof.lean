import Contract

theorem proved : Contract := by
  intro a b
  simp [implementation, norm32, Callee0.implementation, Callee1.implementation,
    Callee0.Callee0.implementation, Callee1.Callee0.implementation, Vergo.Outcome.bind]
