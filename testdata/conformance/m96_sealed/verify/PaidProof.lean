import Contract

theorem proved : Contract := by
  intro p
  refine ⟨?_, ?_, ?_⟩ <;> intro kind
  · simp [implementation, kind]
  · intro some
    simp [implementation, kind, some, Callee0.implementation, Vergo.Outcome.bind]
  · simp [implementation, kind, Callee1.implementation]
