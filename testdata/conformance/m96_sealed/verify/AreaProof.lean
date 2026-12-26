import Contract

theorem proved : Contract := by
  intro s
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro kind
  · simp [implementation, kind]
  · simp [implementation, kind, Callee0.implementation]
  · simp [implementation, kind, Callee2.implementation]
  · intro isNil
    simp [implementation, kind, isNil]
