import Contract

open IPv6Mask

theorem proved : Contract := by
  intro u bit
  unfold implementation
  rw [uint8ToInt (by decide) bit]
  unfold Callee0.implementation
  simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
  rw [sub128Exact (by decide) bit]
  simp only [show 0 ≤ 128 - (bit.toNat : Int) ↔ bit.toNat ≤ 128 by omega]
  by_cases hbit : bit.toNat ≤ 128
  · simp only [hbit, ↓reduceIte, Vergo.Outcome.bind, Callee1.implementation, Callee2.implementation]
    intro i hi
    rw [show (128 - (bit.toNat : Int)).toNat = 128 - bit.toNat by omega, shiftLeftOrZero]
    simp only [pack, ← BitVec.or_append, ← BitVec.not_append]
    change (pack u ||| ~~~((~~~(BitVec.allOnes 64 >>> bit.toNat)) ++
      (BitVec.allOnes 64 <<< (128 - bit.toNat)))).getMsbD i = _
    rw [split_mask _ hbit, BitVec.getMsbD_or, BitVec.getMsbD_not, getMsbD_topMask _ _ hbit hi]
    by_cases h : i < bit.toNat <;> simp [h, hi, pack]
  · simp [hbit, Vergo.Outcome.bind]
