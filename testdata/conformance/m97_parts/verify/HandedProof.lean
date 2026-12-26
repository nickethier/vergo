import Contract

theorem proved : Contract := by
  constructor <;> intros <;>
    simp [implementation, Callee0.implementation, Callee0.Callee0.implementation, Callee0.Callee0.Callee0.implementation,
      Callee1.implementation, Callee1.Callee0.implementation, Callee1.Callee0.Callee0.implementation,
      Callee1.Callee1.implementation, Vergo.Outcome.bind]
