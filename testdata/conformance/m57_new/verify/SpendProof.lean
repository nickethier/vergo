import Contract

theorem proved : Contract := by
  intro balance n low high
  have word (x : Int) (a : -9223372036854775808 ≤ x) (b : x < 9223372036854775808) :
      (BitVec.ofInt 64 x).toInt = x := by
    simp only [BitVec.toInt_ofInt, Int.bmod]
    omega
  have left : 0 < n → n ≤ balance → (BitVec.ofInt 64 (balance - n)).toInt = balance - n :=
    fun _ _ => word _ (by omega) (by omega)
  simp only [implementation, Callee0.implementation, Callee1.implementation]
  grind
