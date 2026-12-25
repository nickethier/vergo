import Contract

theorem proved : Contract := by
  intro n low high
  simp [implementation, Callee0.implementation, Callee1.implementation, Callee1.Callee0.implementation, BitVec.toInt_ofInt, Int.bmod_def]
  omega
