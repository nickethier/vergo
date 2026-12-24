import Contract

theorem proved : Contract := by
  intro size low high
  have valid : ¬ size < 0 := by omega
  have word : (BitVec.ofInt 64 size).toInt = size := by
    simp only [BitVec.toInt_ofInt, Int.bmod]
    omega
  simp [implementation, Callee0.implementation, Callee1.implementation, Callee1.Callee0.implementation, Callee1.Callee1.implementation, Callee2.implementation, valid, word]
