import Contract

theorem proved : Contract := by
  intro m enabled
  cases enabled <;> rfl
