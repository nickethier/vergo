import Contract

theorem proved : Contract := by
  intro balance slot low high
  have word (x : Int) (a : -9223372036854775808 ≤ x) (b : x < 9223372036854775808) :
      (BitVec.ofInt 64 x).toInt = x := by
    simp only [BitVec.toInt_ofInt, Int.bmod]
    omega
  have left : 1 ≤ balance → (BitVec.ofInt 64 (balance - 1)).toInt = balance - 1 :=
    fun _ => word _ (by omega) (by omega)
  have slots : slot = 0 ∨ slot = 1 ∨ ¬ (0 ≤ slot ∧ slot < 2) := by omega
  have money : balance < 0 ∨ balance = 0 ∨ 1 ≤ balance := by omega
  rcases slots with rfl | rfl | outside
  · rcases money with m | rfl | m
    · simp [implementation, Callee0.implementation, Callee1.implementation, Callee2.implementation,
        Vergo.Outcome.bind, m, show ¬ 1 ≤ balance by omega]
      decide
    · decide
    · simp [implementation, Callee0.implementation, Callee1.implementation, Callee2.implementation,
        Vergo.Outcome.bind, m, left m, show ¬ balance < 0 by omega, show ¬ balance < 1 by omega,
        -BitVec.toInt_ofInt]
      decide
  · rcases money with m | rfl | m
    · simp [implementation, Callee0.implementation, Callee1.implementation, Callee2.implementation,
        Vergo.Outcome.bind, m, show ¬ 1 ≤ balance by omega]
      decide
    · decide
    · simp [implementation, Callee0.implementation, Callee1.implementation, Callee2.implementation,
        Vergo.Outcome.bind, m, left m, show ¬ balance < 0 by omega, show ¬ balance < 1 by omega,
        -BitVec.toInt_ofInt]
      decide
  · have a : slot ≠ 0 := by omega
    have b : slot ≠ 1 := by omega
    simp [implementation, Callee2.implementation, Vergo.Outcome.bind, outside, a, b]
