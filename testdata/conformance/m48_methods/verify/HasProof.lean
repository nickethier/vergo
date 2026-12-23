import Contract

-- A mask with 63 keeps the low six bits, at either size of int.
theorem bit {bits : Nat} (w : BitVec 64) (i : Int) (nonneg : 0 ≤ i) (small : i.toNat < 2 ^ bits) (wide : 32 ≤ bits) :
    decide ((w >>> ((BitVec.ofInt bits i) &&& 63).toNat) &&& 1 = 1) = w.getLsbD (i.toNat % 64) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le nonneg
  have mask : ((BitVec.ofInt bits n) &&& 63).toNat = n % 64 := by
    have : 63 < 2 ^ bits := Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) wide)
    simp only [BitVec.toNat_and, BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat,
      Nat.mod_eq_of_lt this]
    rw [Nat.mod_eq_of_lt (by simpa using small)]
    exact Nat.and_two_pow_sub_one_eq_mod n 6
  have low (x : BitVec 64) : decide (x &&& 1 = 1) = x.getLsbD 0 := by
    rw [show (1 : BitVec 64) = 1#64 from rfl, BitVec.and_one_eq_setWidth_ofBool_getLsbD]
    cases x.getLsbD 0 <;> decide
  rw [mask, low]
  simp

theorem proved : Contract := by
  intro s i size
  simp only [indexLimit] at size
  by_cases inside : 0 ≤ i ∧ i < s.f_size
  · have present : Callee0.implementation s i = false := by
      simp only [Callee0.implementation]
      rw [if_neg (by omega), if_neg (by omega)]
    have index : Callee1.implementation i = (i.toNat / 64 : Nat) := by
      simp only [Callee1.implementation, Int.shiftRight_eq_div_pow]
      omega
    simp only [implementation, present, index, inside, and_self, ↓reduceIte, ne_eq, not_true_eq_false]
    by_cases word : i.toNat / 64 < s.f_words.length
    · rw [if_pos (by omega), dif_pos word]
      simp only [Int.toNat_natCast, List.getElem?_eq_getElem word, Option.getD_some]
      rw [bit _ i inside.1 (by omega) (by omega)]
    · rw [if_neg (by omega), dif_neg word]
  · have absent : Callee0.implementation s i = true := by
      simp only [Callee0.implementation]
      split
      · rfl
      · rw [if_pos (by omega)]
    simp [implementation, absent, inside]
