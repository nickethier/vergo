import Contract

theorem proved : Contract := by
  intro a b n
  by_cases h : a = b <;> simp [implementation, h, eq_comm]
