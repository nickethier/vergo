import Contract

theorem proved : Contract := by
  intro a c x y z ha
  by_cases hc : c = 0 <;> by_cases h : c = a <;> simp_all [implementation]
