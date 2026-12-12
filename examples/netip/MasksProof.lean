import Contract

open IPv6Mask

theorem proved : Contract := by
  intro n _ hmax
  by_cases hn : 0 ≤ n
  · simp only [implementation, hn, ↓reduceIte, true_and]
    have hwrap (w : Nat) (hw : (2 : Nat) ^ w = 2 * Target.intLimit) :
        (BitVec.ofInt w (128 - n)).toInt = 128 - n := by
      rw [BitVec.toInt_ofInt, hw, Int.bmod_eq_of_le] <;>
        simp [Target.intLimit] at hmax ⊢ <;> omega
    rw [hwrap _ (by decide)]
    by_cases hn' : n ≤ 128
    · simp only [hn', show 0 ≤ 128 - n by omega, ↓reduceIte]
      intro i hi
      have toNat_sub : (128 - n).toNat = 128 - n.toNat := by omega
      rw [toNat_sub, shiftLeftOrZero]
      change (((~~~(BitVec.allOnes 64 >>> n.toNat)) ++
        (BitVec.allOnes 64 <<< (128 - n.toNat))) : BitVec 128).getMsbD i = _
      rw [split_mask n.toNat (by omega), getMsbD_topMask n.toNat i (by omega) hi]
    · simp [hn']
  · simp [implementation, hn]
