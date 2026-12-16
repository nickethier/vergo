import Contract

theorem proved : Contract := by
  intro a b x y input
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases he : a = b <;>
    cases input <;> by_cases hp : x.f_HasTrue <;> simp_all [implementation, Callee0.implementation]
