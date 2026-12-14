import Contract

theorem proved : Contract := by
  intro x y
  by_cases h : y = 0 <;> simp [implementation, h]
