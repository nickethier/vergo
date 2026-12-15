import Contract

theorem proved : Contract := by
  intro c enabled
  cases enabled <;> rfl
