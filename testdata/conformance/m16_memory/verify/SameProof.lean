import Contract

theorem proved : Contract := by
  intro a b x y
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0 <;> simp_all [implementation]
    exact Ne.symm hb
  by_cases hb : b = 0
  · subst b
    simp_all [implementation]
  by_cases h : a = b <;> simp_all [implementation]
