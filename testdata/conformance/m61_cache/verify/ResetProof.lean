import Contract

theorem proved : Contract := by
  intro max n low high
  have word (x : Int) (_ : 0 ≤ x) (_ : x < 2 ^ 63) : (BitVec.ofInt 64 x).toInt = x := by
    simp only [BitVec.toInt_ofInt, Int.bmod]
    omega
  simp only [implementation, Callee0.implementation, Callee1.implementation]
  grind
