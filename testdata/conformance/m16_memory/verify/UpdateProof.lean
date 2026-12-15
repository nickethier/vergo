import Contract

theorem proved : Contract := by
  intro a b x y d
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp_all [implementation]
