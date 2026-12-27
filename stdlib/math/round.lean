/- Go's math.Round returns what Vergo.Float64.round says, for every number, infinity
   and NaN. TestRoundSource puts the models of the source in front, with an int of
   64 and of 32 bits. -/
namespace RoundSource
open Vergo

abbrev F := Float.format64

/-- The exponent in the bits of x, in a Go uint of w bits. -/
def exponent (w : Nat) (x : BitVec 64) : BitVec w := (BitVec.ofNat w (x >>> (52 : Nat)).toNat) &&& 2047

def source (w : Nat) (x : BitVec 64) : BitVec 64 :=
  if exponent w x < 1023 then
    if exponent w x = 1022 then (x &&& 9223372036854775808) ||| 4607182418800017408 else x &&& 9223372036854775808
  else if exponent w x < 1075 then
    (x + ((2251799813685248 : BitVec 64) >>> (exponent w x - 1023).toNat)) &&& (~~~((4503599627370495 : BitVec 64) >>> (exponent w x - 1023).toNat))
  else x

theorem exponent_eq {w : Nat} (hw : w = 32 ∨ w = 64) (x : BitVec 64) :
    (exponent w x).toNat = x.toNat % 9223372036854775808 / 4503599627370496 := by
  have := Nat.and_two_pow_sub_one_eq_mod ((x.toNat >>> 52) % 2 ^ w) 11
  have := x.isLt
  unfold exponent
  rcases hw with rfl | rfl <;>
    (rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight]
     refine Eq.trans this ?_
     rw [Nat.shiftRight_eq_div_pow]; omega)

theorem sign_bit (x : BitVec 64) :
    (x &&& 9223372036854775808).toNat = if x.toNat < 9223372036854775808 then 0 else 9223372036854775808 := by
  have h : x &&& (9223372036854775808#64) = if x.msb then 9223372036854775808#64 else 0#64 := by
    ext i hi
    have b : (9223372036854775808#64)[i] = decide (i = 63) := by revert i; decide
    rw [BitVec.getElem_and, b]
    by_cases c : i = 63
    · subst c; cases m : x.msb <;> simp [BitVec.msb_eq_getLsbD_last] at m <;> simp [m]
    · cases x.msb <;> simp [c, b]
  show (x &&& (9223372036854775808#64)).toNat = _
  rw [h, BitVec.msb_eq_decide]
  have := x.isLt
  by_cases c : x.toNat < 9223372036854775808
  · rw [if_pos c, if_neg (by simp; omega)]; rfl
  · rw [if_neg c, if_pos (by simp; omega)]; rfl

theorem low_bits (x : BitVec 64) {k : Nat} (h : k ≤ 52) :
    (x &&& (~~~(BitVec.ofNat 64 (2 ^ k - 1)))).toNat = x.toNat - x.toNat % 2 ^ k := by
  have small := Nat.pow_le_pow_right (n := 2) (by decide) h
  have m : (BitVec.ofNat 64 (2 ^ k - 1)).toNat = 2 ^ k - 1 := by rw [BitVec.toNat_ofNat]; omega
  generalize BitVec.ofNat 64 (2 ^ k - 1) = b at m
  have low : (x &&& b).toNat = x.toNat % 2 ^ k := by rw [BitVec.toNat_and, m, Nat.and_two_pow_sub_one_eq_mod]
  have sum : x = (x &&& ~~~b) + (x &&& b) := by
    rw [BitVec.add_eq_or_of_and_eq_zero]
    · ext i hi; simp; cases x[i] <;> cases b[i] <;> simp
    · ext i hi; simp; cases x[i] <;> cases b[i] <;> simp
  have le : (x &&& ~~~b).toNat ≤ x.toNat := by rw [BitVec.toNat_and]; exact Nat.and_le_left
  have t := congrArg BitVec.toNat sum
  rw [BitVec.toNat_add, low] at t
  have := x.isLt
  have := Nat.mod_le x.toNat (2 ^ k)
  omega

theorem or_one (b : Bool) : ((if b then (9223372036854775808 : BitVec 64) else 0) ||| 4607182418800017408).toNat =
    (if b then 9223372036854775808 else 0) + 4607182418800017408 := by cases b <;> decide

/-- The two constants that Go shifts, for each exponent. -/
theorem shifted : ∀ j : Fin 52, ((2251799813685248 : BitVec 64) >>> j.val).toNat = 2 ^ (52 - j.val) / 2 ∧
    (4503599627370495 : BitVec 64) >>> j.val = BitVec.ofNat 64 (2 ^ (52 - j.val) - 1) := by decide

theorem source_eq {w : Nat} (hw : w = 32 ∨ w = 64) (x : BitVec 64) : source w x = Float64.round x := by
  have lt := x.isLt
  have e := exponent_eq hw x
  have s := sign_bit x
  have c1023 : (1023 : BitVec w).toNat = 1023 := by rcases hw with rfl | rfl <;> rfl
  have c1022 : (1022 : BitVec w).toNat = 1022 := by rcases hw with rfl | rfl <;> rfl
  have c1075 : (1075 : BitVec w).toNat = 1075 := by rcases hw with rfl | rfl <;> rfl
  obtain ⟨n, hn⟩ : ∃ n, x.toNat % 9223372036854775808 = n := ⟨_, rfl⟩
  have big : n < 9223372036854775808 := by omega
  rw [hn] at e
  have right : (Float64.round x).toNat = (if x.toNat < 9223372036854775808 then 0 else 9223372036854775808) + Float.half F n ∧
      Float.half F n < 9223372036854775808 := by
    have hh : Float.half F n < 9223372036854775808 := by
      unfold Float.half
      repeat' split
      · decide
      · decide
      · next a b =>
        have b : ¬ n < 4607182418800017408 := b
        have p : Float.step F n ≤ 2 ^ 52 := Nat.pow_le_pow_right (by decide) (show 1075 - n / 4503599627370496 ≤ 52 by omega)
        unfold Float.multiple
        by_cases q : n < 9218868437227405312
        · omega
        · have : Float.step F n = 1 := by
            show 2 ^ (1075 - n / 4503599627370496) = 1
            rw [show 1075 - n / 4503599627370496 = 0 by omega]
          rw [this]; omega
    refine ⟨?_, hh⟩
    unfold Float64.round Float.whole
    show (BitVec.ofNat 64 (if x.toNat < 9223372036854775808 then Float.half F x.toNat else 9223372036854775808 + Float.half F (x.toNat % 9223372036854775808))).toNat = _
    rw [BitVec.toNat_ofNat, hn]
    split
    · rw [show x.toNat = n by omega]; omega
    · omega
  apply BitVec.eq_of_toNat_eq
  rw [right.1]
  unfold source Float.half
  show _ = _ + if n < 4602678819172646912 then 0 else if n < 4607182418800017408 then 4607182418800017408 else _
  by_cases a : n < 4607182418800017408
  · rw [if_pos (by rw [BitVec.lt_def, e, c1023]; omega)]
    by_cases b : n < 4602678819172646912
    · rw [if_neg (by rw [BitVec.toNat_eq, e, c1022]; omega), if_pos b, s]; rfl
    · rw [if_pos (by rw [BitVec.toNat_eq, e, c1022]; omega), if_neg b, if_pos a]
      have : x &&& 9223372036854775808 = if decide (¬ x.toNat < 9223372036854775808) then 9223372036854775808 else 0 := by
        apply BitVec.eq_of_toNat_eq; rw [s]; by_cases c : x.toNat < 9223372036854775808 <;> simp [c]
      rw [this, or_one]
      by_cases c : x.toNat < 9223372036854775808 <;> simp [c]
  · rw [if_neg (by rw [BitVec.lt_def, e, c1023]; omega), if_neg (show ¬ n < 4602678819172646912 by omega), if_neg a]
    show _ = _ + Float.multiple (2 ^ (1075 - n / 4503599627370496)) (n + 2 ^ (1075 - n / 4503599627370496) / 2)
    by_cases b : n < 4841369599423283200
    · rw [if_pos (by rw [BitVec.lt_def, e, c1075]; omega)]
      have k : (exponent w x - 1023).toNat = n / 4503599627370496 - 1023 := by
        rcases hw with rfl | rfl <;>
          (rw [BitVec.toNat_sub, e]; first | (show (2 ^ 32 - 1023 + _) % 2 ^ 32 = _; omega) | (show (2 ^ 64 - 1023 + _) % 2 ^ 64 = _; omega))
      obtain ⟨sh, sm⟩ := shifted ⟨n / 4503599627370496 - 1023, by omega⟩
      simp only at sh sm
      rw [k, sm, low_bits _ (by omega), BitVec.toNat_add, sh, show 52 - (n / 4503599627370496 - 1023) = 1075 - n / 4503599627370496 by omega]
      have small : 1075 - n / 4503599627370496 ≤ 52 := by omega
      generalize 1075 - n / 4503599627370496 = j at small
      have p := Nat.pow_le_pow_right (n := 2) (by decide) small
      have d : (9223372036854775808 : Nat) = 2 ^ j * 2 ^ (63 - j) := by rw [← Nat.pow_add, show j + (63 - j) = 63 by omega]
      have m : (x.toNat + 2 ^ j / 2) % 2 ^ j = (n + 2 ^ j / 2) % 2 ^ j := by
        by_cases c : x.toNat < 9223372036854775808
        · rw [show x.toNat = n by omega]
        · rw [show x.toNat + 2 ^ j / 2 = 2 ^ j * 2 ^ (63 - j) + (n + 2 ^ j / 2) by omega, Nat.mul_add_mod]
      rw [Nat.mod_eq_of_lt (show x.toNat + 2 ^ j / 2 < 2 ^ 64 by omega), m]
      have := Nat.mod_le (n + 2 ^ j / 2) (2 ^ j)
      unfold Float.multiple
      split <;> omega
    · rw [if_neg (by rw [BitVec.lt_def, e, c1075]; omega), show 1075 - n / 4503599627370496 = 0 by omega]
      unfold Float.multiple
      split <;> omega

theorem proved : (∀ x, Source64.implementation x = Float64.round x) ∧ (∀ x, Source32.implementation x = Float64.round x) :=
  ⟨source_eq (w := 64) (.inr rfl), source_eq (w := 32) (.inl rfl)⟩
end RoundSource
