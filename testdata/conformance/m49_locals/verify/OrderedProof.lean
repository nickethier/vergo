import Contract

theorem proved : Contract := by
  intro balance n low high
  have word : 0 < n → n ≤ balance → (BitVec.ofInt 64 (balance - n)).toInt = balance - n := by
    intro _ _
    simp only [BitVec.toInt_ofInt, Int.bmod]
    omega
  simp only [implementation, Callee0.implementation]
  grind
