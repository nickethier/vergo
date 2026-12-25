import Contract

theorem proved : Contract := by
  intro c name
  simp only [implementation]
  split <;> rfl
