import Contract

theorem proved : Contract := by
  intro balance n low high
  have word (x : Int) (a : -9223372036854775808 ≤ x) (b : x < 9223372036854775808) :
      (BitVec.ofInt 64 x).toInt = x := by
    simp only [BitVec.toInt_ofInt, Int.bmod]
    omega
  have left : 0 < n → n ≤ balance → (BitVec.ofInt 64 (balance - n)).toInt = balance - n :=
    fun _ _ => word _ (by omega) (by omega)
  by_cases p : balance < 0
  · have zero : max balance 0 = 0 := by omega
    have a : ¬ (0 < n ∧ n ≤ balance) := by omega
    by_cases q : n ≤ 0
    · simp [implementation, Callee0.implementation, Callee0.Callee0.implementation,
        Callee0.Callee1.implementation, p, zero, a, q]
    · have r : n > 0 := by omega
      have s : balance < n := by omega
      simp [implementation, Callee0.implementation, Callee0.Callee0.implementation,
        Callee0.Callee1.implementation, p, zero, q, r, s]
  · have same : max balance 0 = balance := by omega
    by_cases q : n ≤ 0
    · have a : ¬ (0 < n ∧ n ≤ balance) := by omega
      simp [implementation, Callee0.implementation, Callee0.Callee0.implementation,
        Callee0.Callee1.implementation, p, same, a, q]
    · by_cases r : n > balance
      · have a : ¬ (0 < n ∧ n ≤ balance) := by omega
        simp [implementation, Callee0.implementation, Callee0.Callee0.implementation,
          Callee0.Callee1.implementation, p, same, a, q, r]
      · have a : 0 < n ∧ n ≤ balance := by omega
        simp [implementation, Callee0.implementation, Callee0.Callee0.implementation,
          Callee0.Callee1.implementation, Callee1.implementation, p, a, q, r, left a.1 a.2,
          -BitVec.toInt_ofInt]
