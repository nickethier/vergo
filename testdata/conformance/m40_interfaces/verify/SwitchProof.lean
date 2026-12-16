import Contract

theorem proved : Contract := by
  intro n b p
  cases b <;> cases p <;> rfl
