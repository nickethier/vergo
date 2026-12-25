import Contract

theorem proved : Contract := by
  intro n x low high least most
  simp [implementation, Callee0.implementation, BitVec.toInt_ofInt, Int.bmod_def]
  omega
