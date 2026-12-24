import Contract

theorem proved : Contract := by
  intro balance n low high
  have word (x : Int) (a : -9223372036854775808 ≤ x) (b : x < 9223372036854775808) :
      (BitVec.ofInt 64 x).toInt = x := by
    simp only [BitVec.toInt_ofInt, Int.bmod]
    omega
  have left : (BitVec.ofInt 64 (n - 1)).toInt = n - 1 := word _ (by omega) (by omega)
  by_cases p : balance < 0
  · have zero : max balance 0 = 0 := by omega
    simp [implementation, Callee0.implementation, Callee1.implementation, Callee2.implementation,
      Vergo.Outcome.bind, p, zero, left, -BitVec.toInt_ofInt]
  · have same : max balance 0 = balance := by omega
    simp [implementation, Callee0.implementation, Callee1.implementation, Callee2.implementation,
      Vergo.Outcome.bind, p, same, left, -BitVec.toInt_ofInt]
