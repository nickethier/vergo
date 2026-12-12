import Std

namespace Vergo.WordArithmetic

private def add64 (x y c : BitVec 64) : BitVec 64 × BitVec 64 :=
  let sum := x + y + c
  (sum, ((x &&& y) ||| ((x ||| y) &&& (~~~sum))) >>> 63)

private def sub64 (x y c : BitVec 64) : BitVec 64 × BitVec 64 :=
  let diff := x - y - c
  (diff, ((~~~x &&& y) ||| (~~~(x ^^^ y) &&& diff)) >>> 63)

private theorem topBit (w : BitVec 64) : w.toNat / 2^63 = 0 ∨ w.toNat / 2^63 = 1 := by
  omega

private theorem carry (x y c : BitVec 64) (hc : c.toNat ≤ 1) :
    let z := add64 x y c
    z.2.toNat ≤ 1 ∧ z.1.toNat + 2^64 * z.2.toNat = x.toNat + y.toNat + c.toNat := by
  simp only [add64, BitVec.toNat_ushiftRight, BitVec.toNat_or,
    BitVec.toNat_and, BitVec.toNat_not, BitVec.toNat_add, Nat.mod_add_mod,
    Nat.shiftRight_or_distrib, Nat.shiftRight_and_distrib]
  simp only [Nat.shiftRight_eq_div_pow]
  -- Go computes the carry from the most significant bits of the operands and sum.
  have inv := topBit (~~~(x + y + c))
  simp only [BitVec.toNat_not, BitVec.toNat_add, Nat.mod_add_mod] at inv
  rcases topBit x with hx | hx <;> rcases topBit y with hy | hy <;> rcases inv with hs | hs <;>
    rw [hx, hy, hs] <;> simp <;> omega

private theorem borrow (x y c : BitVec 64) (hc : c.toNat ≤ 1) :
    let z := sub64 x y c
    z.2.toNat ≤ 1 ∧
      z.1.toNat + y.toNat + c.toNat = x.toNat + 2^64 * z.2.toNat := by
  simp only [sub64, BitVec.not_xor_left, BitVec.toNat_ushiftRight,
    BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_xor, BitVec.toNat_not, BitVec.toNat_sub,
    Nat.add_mod_mod, Nat.shiftRight_or_distrib, Nat.shiftRight_and_distrib, Nat.shiftRight_xor_distrib]
  simp only [Nat.shiftRight_eq_div_pow]
  -- Go computes the borrow from the most significant bits of the operands and difference.
  have inv := topBit (~~~x)
  simp only [BitVec.toNat_not] at inv
  have diff := topBit (x - y - c)
  simp only [BitVec.toNat_sub, Nat.add_mod_mod] at diff
  rcases inv with hx | hx <;> rcases topBit y with hy | hy <;> rcases diff with hd | hd <;>
    rw [hx, hy, hd] <;> simp <;> omega

private theorem packed (a b : BitVec 64) :
    (a ++ b).toNat = a.toNat * 2^64 + b.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]

theorem appendAddOne (hi lo : BitVec 64) :
    let z := add64 lo 1 0
    ((hi + z.2) ++ z.1 : BitVec 128) = (hi ++ lo) + (1 : BitVec 128) := by
  have h := carry lo 1 0 (by decide)
  change _ ∧ (add64 lo 1 0).1.toNat + 2^64 * (add64 lo 1 0).2.toNat = lo.toNat + 1 at h
  apply BitVec.eq_of_toNat_eq
  rw [packed, BitVec.toNat_add, BitVec.toNat_add, packed]
  have one : (1 : BitVec 128).toNat = 1 := rfl
  omega

theorem appendSubOne (hi lo : BitVec 64) :
    let z := sub64 lo 1 0
    ((hi - z.2) ++ z.1 : BitVec 128) = (hi ++ lo) - (1 : BitVec 128) := by
  have h := borrow lo 1 0 (by decide)
  change _ ∧ (sub64 lo 1 0).1.toNat + 1 = lo.toNat + 2^64 * (sub64 lo 1 0).2.toNat at h
  apply BitVec.eq_of_toNat_eq
  rw [packed, BitVec.toNat_sub, BitVec.toNat_sub, packed]
  have one : (1 : BitVec 128).toNat = 1 := rfl
  omega

end Vergo.WordArithmetic
