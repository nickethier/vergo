import Contract

private theorem wrap {x : Int} (low : 0 ≤ x) (high : x < 2147483647) :
    (BitVec.ofInt 64 (1 + x)).toInt = x + 1 ∧ (BitVec.ofInt 32 (1 + x)).toInt = x + 1 := by
  simp only [BitVec.toInt_ofInt]
  constructor <;> (rw [Int.bmod_eq_of_le (by omega) (by omega)]; omega)

theorem proved : Contract := by
  intro items changes i qty low high
  by_cases inside : 0 ≤ i ∧ i < items.length <;>
    simp only [implementation, inside, wrap low high, and_self, if_true, if_false]
