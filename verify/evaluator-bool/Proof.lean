import Contract

theorem proved : Contract := by
  intro b
  cases b <;> decide
