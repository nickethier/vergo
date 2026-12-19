import Contract

theorem proved : Contract := by
  intro a b step
  by_cases ha : a < step <;> by_cases hb : b < step <;>
    simp [implementation, ha, hb]
