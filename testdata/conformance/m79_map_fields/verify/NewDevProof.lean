import Contract

theorem proved : Contract := by
  intro name env
  by_cases h : env = [101, 110, 118]
  · subst h; rfl
  · have other : (([101, 110, 118] : List (BitVec 8)) == env) = false := beq_false_of_ne (Ne.symm h)
    simp only [implementation, Callee0.implementation, Callee1.implementation, List.lookup, other, h]
    rfl
