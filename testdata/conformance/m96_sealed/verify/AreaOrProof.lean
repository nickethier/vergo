import Contract

theorem proved : Contract := by
  intro s other
  constructor <;> intro kind
  · simp [implementation, kind]
  · simp [implementation, kind, Callee0.implementation]
