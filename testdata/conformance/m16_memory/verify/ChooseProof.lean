import Contract

theorem proved : Contract := by
  intro a b x y first
  cases first <;> by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    by_cases h : a = b <;> simp_all [implementation]
