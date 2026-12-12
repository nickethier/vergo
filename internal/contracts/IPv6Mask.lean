import Std

namespace IPv6Mask

def topMask (n : Nat) : BitVec 128 := BitVec.allOnes 128 <<< (128 - n)

theorem getLsbD_topMask (n i : Nat) (hi : i < 128) :
    (topMask n).getLsbD i = decide (128 - n ≤ i) := by
  simp only [topMask, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes,
    hi, decide_true, Bool.true_and, show i - (128 - n) < 128 by omega,
    Bool.and_true, ← decide_not, Nat.not_lt]

theorem split_mask (n : Nat) (hn : n ≤ 128) :
    (~~~(BitVec.allOnes 64 >>> n)) ++ (BitVec.allOnes 64 <<< (128 - n)) = topMask n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_topMask n i hi, BitVec.getLsbD_append]
  by_cases lo : i < 64
  · simp only [lo, if_true, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes,
      decide_true, Bool.true_and, show i - (128 - n) < 64 by omega, Bool.and_true,
      ← decide_not, Nat.not_lt]
  · simp only [lo, if_false, BitVec.getLsbD_not, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_allOnes, show i - 64 < 64 by omega, decide_true, Bool.true_and,
      ← decide_not, Nat.not_lt]
    rw [decide_eq_decide]
    omega

theorem getMsbD_topMask (n i : Nat) (hn : n ≤ 128) (hi : i < 128) :
    (topMask n).getMsbD i = decide (i < n) := by
  rw [BitVec.getMsbD_eq_getLsbD, getLsbD_topMask n _ (by omega)]
  simp only [hi, decide_true, Bool.true_and]
  rw [decide_eq_decide]
  omega

theorem shiftLeftOrZero (x : BitVec w) (n : Nat) :
    (if n < w then x <<< n else 0) = x <<< n := by
  by_cases h : n < w
  · simp [h]
  · simp [h, BitVec.shiftLeft_eq_zero (Nat.le_of_not_lt h)]

theorem uint8ToInt {w : Nat} (hw : 256 ≤ 2 ^ w / 2) (bit : BitVec 8) :
    (BitVec.ofNat w bit.toNat).toInt = (bit.toNat : Int) := by
  rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega

theorem sub128Exact {w : Nat} (hw : 256 ≤ 2 ^ w / 2) (bit : BitVec 8) :
    (BitVec.ofInt w (128 - (bit.toNat : Int))).toInt = 128 - (bit.toNat : Int) := by
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega

end IPv6Mask
