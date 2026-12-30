import Contract

theorem proved : Contract := by
  intro step last low high
  simp only [indexLimit] at low high
  by_cases h : step ≤ 0
  · simp [implementation, h]
  · simp [implementation, Callee0.implementation, Vergo.Outcome.bind, h, BitVec.toInt_ofInt, Int.bmod]
    omega
