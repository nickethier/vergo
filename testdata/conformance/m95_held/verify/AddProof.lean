import Contract

private theorem bit (i : BitVec 64) : (i &&& 63).toNat = i.toNat % 64 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod i.toNat 6

theorem proved : Contract := by
  intro words i bound
  have low : i.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  by_cases inside : i.toNat / 64 < words.length
  · -- A 32-bit target limits a larger index first.
    have index : (BitVec.ofNat 64 (i >>> 6).toNat).toInt = ((i.toNat / 64 : Nat) : Int) ∧
        (BitVec.ofNat 32 (if i >>> 6 ≤ 2147483647 then i >>> 6 else 2147483647).toNat).toInt = ((i.toNat / 64 : Nat) : Int) := by
      have small : i >>> 6 ≤ 2147483647 := by simp [BitVec.le_def, Nat.shiftRight_eq_div_pow]; omega
      constructor
      all_goals
        simp only [small, if_true, BitVec.toInt_ofNat', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.reducePow]
        exact Int.bmod_eq_of_le (by omega) (by omega)
    have both : 0 ≤ ((i.toNat / 64 : Nat) : Int) ∧ ((i.toNat / 64 : Nat) : Int) < words.length := by omega
    simp only [implementation, index, bit, low, both, inside, and_self, if_true, Int.toNat_natCast]
  · have index : ¬ (BitVec.ofNat 64 (i >>> 6).toNat).toInt < (words.length : Int) ∧
        ¬ (BitVec.ofNat 32 (if i >>> 6 ≤ 2147483647 then i >>> 6 else 2147483647).toNat).toInt < (words.length : Int) := by
      have large := i.isLt
      constructor
      · simp only [BitVec.toInt_ofNat', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.reducePow]
        rw [Int.bmod_eq_of_le (by omega) (by omega)]
        omega
      · split
        · next h =>
          have small : i.toNat / 64 ≤ 2147483647 := by simpa [BitVec.le_def, Nat.shiftRight_eq_div_pow] using h
          simp only [BitVec.toInt_ofNat', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.reducePow]
          rw [Int.bmod_eq_of_le (by omega) (by omega)]
          omega
        · simp; omega
    simp only [implementation, index, inside, and_false, if_false]
