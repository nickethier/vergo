import Contract

theorem proved : Contract := by
  intro a b x y amount
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases he : a = b <;>
    simp_all [implementation, Callee1.implementation, Callee2.implementation,
      Callee3.implementation, Callee4.implementation, BitVec.sub_add_cancel]
