import Contract

theorem proved : Contract := by
  intro runs low high
  simp only [implementation, Callee0.implementation, BitVec.toInt_ofInt, Int.bmod]
  omega
