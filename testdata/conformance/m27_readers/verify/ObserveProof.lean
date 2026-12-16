import Contract

theorem proved : Contract := by
  intro a b x y enabled
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases he : a = b <;>
    cases enabled <;> simp_all [implementation, Callee0.implementation]
