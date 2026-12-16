import Contract

theorem proved : Contract := by
  intro a b reset
  cases reset <;> by_cases h : a = b <;> simp [implementation, h]
