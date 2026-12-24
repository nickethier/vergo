import Contract

theorem proved : Contract := by
  intro balance n
  have word (x : Int) (a : 0 ≤ x) (b : x ≤ 1000) : (BitVec.ofInt 64 x).toInt = x := by
    simp only [BitVec.toInt_ofInt, Int.bmod]
    omega
  have left : balance ≤ 1000 → 0 < n → n ≤ balance → (BitVec.ofInt 64 (balance - n)).toInt = balance - n :=
    fun _ _ _ => word _ (by omega) (by omega)
  simp only [implementation, Callee0.implementation, Callee0.Callee0.implementation, Callee1.implementation]
  grind
