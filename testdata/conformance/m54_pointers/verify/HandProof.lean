import Contract

theorem proved : Contract := by
  intro a b x y owner
  simp only [implementation, Callee0.implementation, Callee1.implementation]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases h : a = b <;> simp_all
