import Contract

set_option maxHeartbeats 1000000 in
theorem proved : Contract := by
  intro x k low high least most
  by_cases h : k < 0
  · have zero : max k 0 = 0 := by omega
    simp [implementation, Callee0.implementation, Callee1.implementation, Callee1.Callee0.implementation, Callee1.Callee0.Callee0.implementation,
      Callee1.Callee1.implementation, Callee1.Callee1.Callee0.implementation, h, zero, BitVec.toInt_ofInt, Int.bmod_def]
    omega
  · have same : max k 0 = k := by omega
    have positive : 0 ≤ x * k := Int.mul_nonneg low (by omega)
    have small : x * k ≤ 1000 * 1000 := Int.mul_le_mul high most (by omega) (by decide)
    simp [implementation, Callee0.implementation, Callee1.implementation, Callee1.Callee0.implementation, Callee1.Callee0.Callee0.implementation,
      Callee1.Callee1.implementation, Callee1.Callee1.Callee0.implementation, h, same, BitVec.toInt_ofInt, Int.bmod_def]
    generalize x * k = p at *
    omega
