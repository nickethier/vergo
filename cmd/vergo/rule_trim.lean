import RuleText

/- What strings.TrimSpace returns.

   Go looks for the first and the last byte that is not white space. If it finds
   a byte outside ASCII, it goes on with whole characters, which it decodes with
   the help of tables, and calls unicode.IsSpace, which has more tables. The
   result is `trim`, which needs none of them. This is proved here once, for a
   copy of each function as Vergo models it. The rule prover shows that the
   functions in a rule's model are these copies. -/
namespace RuleTrim
open Lean Meta Elab Tactic RuleArithmetic RuleText

/-! ### Go's decoder of a character -/

set_option linter.unusedVariables false in
/-- The model of utf8.DecodeRuneInString for a string that does not start with an
ASCII character, as Vergo generates it. The generated one is equal by definition. -/
def goDecode {O : Type} (w : Nat) (t0 t1 t2 : List Nat) (done : Int × Int → O) (panic : O) (s : List (BitVec 8)) : O :=
  (if (s.length : Int) < 1 then (done ((65533 : Int), 0)) else (if 0 ≤ 0 ∧ 0 < (s.length : Int) then (if (BitVec.ofNat 8 ((t0[((s[(Int.toNat
    0)]?).getD 0).toNat]?).getD 0)) ≥ 240 then (if 0 ≤ 0 ∧ 0 < (s.length : Int) then (done (((BitVec.ofInt 32 ((BitVec.ofInt 32 (BitVec.ofNat 32
    ((s[(Int.toNat 0)]?).getD 0).toNat).toInt) &&& (~~~(BitVec.ofInt 32 ((((BitVec.ofInt 32 (BitVec.ofNat 32 (BitVec.ofNat 8 ((t0[((s[(Int.toNat
    0)]?).getD 0).toNat]?).getD 0)).toNat).toInt) <<< (min (31 : BitVec 64).toNat 32 : Nat)).toInt : Int) >>> (min (31 : BitVec 64).toNat 32 :
    Nat))))).toInt) ||| (BitVec.ofInt 32 ((BitVec.ofInt 32 (65533 : Int)) &&& (BitVec.ofInt 32 ((((BitVec.ofInt 32 (BitVec.ofNat 32 (BitVec.ofNat 8
    ((t0[((s[(Int.toNat 0)]?).getD 0).toNat]?).getD 0)).toNat).toInt) <<< (min (31 : BitVec 64).toNat 32 : Nat)).toInt : Int) >>> (min (31 : BitVec
    64).toNat 32 : Nat)))).toInt)).toInt, 1)) else panic) else (if (s.length : Int) < (BitVec.ofNat w ((BitVec.ofNat 8 ((t0[((s[(Int.toNat
    0)]?).getD 0).toNat]?).getD 0)) &&& 7).toNat).toInt then (done ((65533 : Int), 1)) else (if 0 ≤ 1 ∧ 1 < (s.length : Int) then (if ((s[(Int.toNat
    1)]?).getD 0) < (BitVec.ofNat 8 ((t1[(((BitVec.ofNat 8 ((t0[((s[(Int.toNat 0)]?).getD 0).toNat]?).getD 0)) : BitVec 8) >>> (4 :
    Nat)).toNat]?).getD 0)) then (done ((65533 : Int), 1)) else (if (BitVec.ofNat 8 ((t2[(((BitVec.ofNat 8 ((t0[((s[(Int.toNat 0)]?).getD
    0).toNat]?).getD 0)) : BitVec 8) >>> (4 : Nat)).toNat]?).getD 0)) < ((s[(Int.toNat 1)]?).getD 0) then (done ((65533 : Int), 1)) else (if
    (BitVec.ofNat w ((BitVec.ofNat 8 ((t0[((s[(Int.toNat 0)]?).getD 0).toNat]?).getD 0)) &&& 7).toNat).toInt ≤ 2 then (done (((BitVec.ofInt 32
    ((BitVec.ofInt 32 (BitVec.ofNat 32 (((s[(Int.toNat 0)]?).getD 0) &&& 31).toNat).toInt) <<< (min (6 : BitVec 64).toNat 32 : Nat)).toInt) |||
    (BitVec.ofInt 32 (BitVec.ofNat 32 (((s[(Int.toNat 1)]?).getD 0) &&& 63).toNat).toInt)).toInt, 2)) else (if 0 ≤ 2 ∧ 2 < (s.length : Int) then (if
    ((s[(Int.toNat 2)]?).getD 0) < 128 then (done ((65533 : Int), 1)) else (if 191 < ((s[(Int.toNat 2)]?).getD 0) then (done ((65533 : Int), 1))
    else (if (BitVec.ofNat w ((BitVec.ofNat 8 ((t0[((s[(Int.toNat 0)]?).getD 0).toNat]?).getD 0)) &&& 7).toNat).toInt ≤ 3 then (done (((BitVec.ofInt
    32 ((BitVec.ofInt 32 ((BitVec.ofInt 32 (BitVec.ofNat 32 (((s[(Int.toNat 0)]?).getD 0) &&& 15).toNat).toInt) <<< (min (12 : BitVec 64).toNat 32 :
    Nat)).toInt) ||| (BitVec.ofInt 32 ((BitVec.ofInt 32 (BitVec.ofNat 32 (((s[(Int.toNat 1)]?).getD 0) &&& 63).toNat).toInt) <<< (min (6 : BitVec
    64).toNat 32 : Nat)).toInt)).toInt) ||| (BitVec.ofInt 32 (BitVec.ofNat 32 (((s[(Int.toNat 2)]?).getD 0) &&& 63).toNat).toInt)).toInt, 3)) else
    (if 0 ≤ 3 ∧ 3 < (s.length : Int) then (if ((s[(Int.toNat 3)]?).getD 0) < 128 then (done ((65533 : Int), 1)) else (if 191 < ((s[(Int.toNat
    3)]?).getD 0) then (done ((65533 : Int), 1)) else (done (((BitVec.ofInt 32 ((BitVec.ofInt 32 ((BitVec.ofInt 32 ((BitVec.ofInt 32 (BitVec.ofNat
    32 (((s[(Int.toNat 0)]?).getD 0) &&& 7).toNat).toInt) <<< (min (18 : BitVec 64).toNat 32 : Nat)).toInt) ||| (BitVec.ofInt 32 ((BitVec.ofInt 32
    (BitVec.ofNat 32 (((s[(Int.toNat 1)]?).getD 0) &&& 63).toNat).toInt) <<< (min (12 : BitVec 64).toNat 32 : Nat)).toInt)).toInt) ||| (BitVec.ofInt
    32 ((BitVec.ofInt 32 (BitVec.ofNat 32 (((s[(Int.toNat 2)]?).getD 0) &&& 63).toNat).toInt) <<< (min (6 : BitVec 64).toNat 32 :
    Nat)).toInt)).toInt) ||| (BitVec.ofInt 32 (BitVec.ofNat 32 (((s[(Int.toNat 3)]?).getD 0) &&& 63).toNat).toInt)).toInt, 4)))) else panic)))) else
    panic)))) else panic))) else panic))

/-- What Go's tables say about the first byte of a character. -/
def first (a : Nat) : Nat :=
  if a < 128 then 240 else if a < 194 then 241 else if a < 224 then 2 else if a = 224 then 19 else if a < 237 then 3
  else if a = 237 then 35 else if a < 240 then 3 else if a = 240 then 52 else if a < 244 then 4 else if a = 244 then 68 else 241

theorem flat (x : BitVec 32) : BitVec.ofInt 32 x.toInt = x := BitVec.ofInt_toInt
theorem part (a m : BitVec 8) : (BitVec.ofNat 32 (a &&& m).toNat).toNat = a.toNat &&& m.toNat := by
  have := (a &&& m).isLt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_and]
theorem mask (a k : Nat) : a &&& (2 ^ k - 1) = a % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod ..
theorem shifted (x : BitVec 32) (k n : Nat) (h : x.toNat < 2 ^ n) (hk : n + k ≤ 32) : (x <<< k).toNat = x.toNat * 2 ^ k := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
  calc x.toNat * 2 ^ k < 2 ^ n * 2 ^ k := Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos k)
    _ = 2 ^ (n + k) := (Nat.pow_add ..).symm
    _ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hk
theorem joined (x y : BitVec 32) (k m : Nat) (hx : x.toNat = m * 2 ^ k) (hy : y.toNat < 2 ^ k) : (x ||| y).toNat = m * 2 ^ k + y.toNat := by
  rw [BitVec.toNat_or, hx, Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt hy]
theorem positive (x : BitVec 32) (n : Nat) (h : x.toNat = n) (small : n < 2147483648) : x.toInt = n := by
  rw [BitVec.toInt_eq_toNat_of_lt (by omega), h]

theorem two (a b : BitVec 8) : (((BitVec.ofInt 32 ((BitVec.ofInt 32 (BitVec.ofNat 32 (a &&& 31).toNat).toInt) <<< (min (6 : BitVec 64).toNat 32 : Nat)).toInt) |||
    (BitVec.ofInt 32 (BitVec.ofNat 32 (b &&& 63).toNat).toInt)).toInt : Int) = ((a.toNat % 32 * 64 + b.toNat % 64 : Nat) : Int) := by
  simp only [flat, show min (6 : BitVec 64).toNat 32 = 6 from rfl]
  have ha : (BitVec.ofNat 32 (a &&& 31).toNat).toNat = a.toNat % 32 := by rw [part]; exact mask _ 5
  have hb : (BitVec.ofNat 32 (b &&& 63).toNat).toNat = b.toNat % 64 := by rw [part]; exact mask _ 6
  refine positive _ _ ?_ (by omega)
  rw [joined _ _ 6 (a.toNat % 32) (by rw [shifted _ 6 5 (by omega) (by omega), ha]) (by omega), hb]
theorem three (a b c : BitVec 8) : (((BitVec.ofInt 32 ((BitVec.ofInt 32 ((BitVec.ofInt 32 (BitVec.ofNat 32 (a &&& 15).toNat).toInt) <<< (min (12 : BitVec 64).toNat 32 : Nat)).toInt) |||
    (BitVec.ofInt 32 ((BitVec.ofInt 32 (BitVec.ofNat 32 (b &&& 63).toNat).toInt) <<< (min (6 : BitVec 64).toNat 32 : Nat)).toInt)).toInt) |||
    (BitVec.ofInt 32 (BitVec.ofNat 32 (c &&& 63).toNat).toInt)).toInt : Int) = ((a.toNat % 16 * 4096 + b.toNat % 64 * 64 + c.toNat % 64 : Nat) : Int) := by
  simp only [flat, show min (6 : BitVec 64).toNat 32 = 6 from rfl, show min (12 : BitVec 64).toNat 32 = 12 from rfl]
  have ha : (BitVec.ofNat 32 (a &&& 15).toNat).toNat = a.toNat % 16 := by rw [part]; exact mask _ 4
  have hb : (BitVec.ofNat 32 (b &&& 63).toNat).toNat = b.toNat % 64 := by rw [part]; exact mask _ 6
  have hc : (BitVec.ofNat 32 (c &&& 63).toNat).toNat = c.toNat % 64 := by rw [part]; exact mask _ 6
  have sb := shifted (BitVec.ofNat 32 (b &&& 63).toNat) 6 6 (by omega) (by omega)
  have hab := joined ((BitVec.ofNat 32 (a &&& 15).toNat) <<< 12) _ 12 (a.toNat % 16) (by rw [shifted _ 12 4 (by omega) (by omega), ha]) (show ((BitVec.ofNat 32 (b &&& 63).toNat) <<< 6).toNat < 2 ^ 12 by omega)
  refine positive _ _ ?_ (by omega)
  rw [joined _ _ 6 (a.toNat % 16 * 64 + b.toNat % 64) (by rw [hab, sb]; omega) (by omega), hc]; omega
theorem four (a b c d : BitVec 8) : (((BitVec.ofInt 32 ((BitVec.ofInt 32 ((BitVec.ofInt 32 ((BitVec.ofInt 32 (BitVec.ofNat 32 (a &&& 7).toNat).toInt) <<< (min (18 : BitVec 64).toNat 32 : Nat)).toInt) |||
    (BitVec.ofInt 32 ((BitVec.ofInt 32 (BitVec.ofNat 32 (b &&& 63).toNat).toInt) <<< (min (12 : BitVec 64).toNat 32 : Nat)).toInt)).toInt) |||
    (BitVec.ofInt 32 ((BitVec.ofInt 32 (BitVec.ofNat 32 (c &&& 63).toNat).toInt) <<< (min (6 : BitVec 64).toNat 32 : Nat)).toInt)).toInt) |||
    (BitVec.ofInt 32 (BitVec.ofNat 32 (d &&& 63).toNat).toInt)).toInt : Int) =
    ((a.toNat % 8 * 262144 + b.toNat % 64 * 4096 + c.toNat % 64 * 64 + d.toNat % 64 : Nat) : Int) := by
  simp only [flat, show min (6 : BitVec 64).toNat 32 = 6 from rfl, show min (12 : BitVec 64).toNat 32 = 12 from rfl, show min (18 : BitVec 64).toNat 32 = 18 from rfl]
  have ha : (BitVec.ofNat 32 (a &&& 7).toNat).toNat = a.toNat % 8 := by rw [part]; exact mask _ 3
  have hb : (BitVec.ofNat 32 (b &&& 63).toNat).toNat = b.toNat % 64 := by rw [part]; exact mask _ 6
  have hc : (BitVec.ofNat 32 (c &&& 63).toNat).toNat = c.toNat % 64 := by rw [part]; exact mask _ 6
  have hd : (BitVec.ofNat 32 (d &&& 63).toNat).toNat = d.toNat % 64 := by rw [part]; exact mask _ 6
  have sb := shifted (BitVec.ofNat 32 (b &&& 63).toNat) 12 6 (by omega) (by omega)
  have sc := shifted (BitVec.ofNat 32 (c &&& 63).toNat) 6 6 (by omega) (by omega)
  have hab := joined ((BitVec.ofNat 32 (a &&& 7).toNat) <<< 18) _ 18 (a.toNat % 8) (by rw [shifted _ 18 3 (by omega) (by omega), ha]) (show ((BitVec.ofNat 32 (b &&& 63).toNat) <<< 12).toNat < 2 ^ 18 by omega)
  have habc := joined _ _ 12 (a.toNat % 8 * 64 + b.toNat % 64) (by rw [hab, sb]; omega) (show ((BitVec.ofNat 32 (c &&& 63).toNat) <<< 6).toNat < 2 ^ 12 by omega)
  refine positive _ _ ?_ (by omega)
  rw [joined _ _ 6 (a.toNat % 8 * 4096 + b.toNat % 64 * 64 + c.toNat % 64) (by rw [habc, sc]; omega) (by omega), hd]; omega

/-- What an ASCII first byte and an invalid one give. -/
theorem masked (a : BitVec 8) : (((BitVec.ofInt 32 ((BitVec.ofInt 32 (BitVec.ofNat 32 a.toNat).toInt) &&& (~~~(BitVec.ofInt 32 ((((BitVec.ofInt 32 (BitVec.ofNat 32 (BitVec.ofNat 8 241).toNat).toInt) <<< (min (31 : BitVec 64).toNat 32 : Nat)).toInt : Int) >>> (min (31 : BitVec 64).toNat 32 : Nat))))).toInt) ||| (BitVec.ofInt 32 ((BitVec.ofInt 32 (65533 : Int)) &&& (BitVec.ofInt 32 ((((BitVec.ofInt 32 (BitVec.ofNat 32 (BitVec.ofNat 8 241).toNat).toInt) <<< (min (31 : BitVec 64).toNat 32 : Nat)).toInt : Int) >>> (min (31 : BitVec 64).toNat 32 : Nat)))).toInt)).toInt : Int) = 65533 := by
  rw [show BitVec.ofInt 32 ((((BitVec.ofInt 32 (BitVec.ofNat 32 (BitVec.ofNat 8 241).toNat).toInt) <<< (min (31 : BitVec 64).toNat 32 : Nat)).toInt : Int) >>> (min (31 : BitVec 64).toNat 32 : Nat)) = BitVec.allOnes 32 from by decide]
  simp only [flat, BitVec.not_allOnes, BitVec.and_zero, BitVec.zero_or]; decide
theorem unmasked (a : BitVec 8) : (((BitVec.ofInt 32 ((BitVec.ofInt 32 (BitVec.ofNat 32 a.toNat).toInt) &&& (~~~(BitVec.ofInt 32 ((((BitVec.ofInt 32 (BitVec.ofNat 32 (BitVec.ofNat 8 240).toNat).toInt) <<< (min (31 : BitVec 64).toNat 32 : Nat)).toInt : Int) >>> (min (31 : BitVec 64).toNat 32 : Nat))))).toInt) ||| (BitVec.ofInt 32 ((BitVec.ofInt 32 (65533 : Int)) &&& (BitVec.ofInt 32 ((((BitVec.ofInt 32 (BitVec.ofNat 32 (BitVec.ofNat 8 240).toNat).toInt) <<< (min (31 : BitVec 64).toNat 32 : Nat)).toInt : Int) >>> (min (31 : BitVec 64).toNat 32 : Nat)))).toInt)).toInt : Int) = a.toNat := by
  rw [show BitVec.ofInt 32 ((((BitVec.ofInt 32 (BitVec.ofNat 32 (BitVec.ofNat 8 240).toNat).toInt) <<< (min (31 : BitVec 64).toNat 32 : Nat)).toInt : Int) >>> (min (31 : BitVec 64).toNat 32 : Nat)) = 0#32 from by decide]
  simp only [flat, BitVec.not_zero, BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero]; exact word a

/-- Go's table for the first byte of a character. -/
def firsts : List Nat :=
  [240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240,
   240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240,
   240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240,
   240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240,
   240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240,
   240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240,
   240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240,
   240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240,
   241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241,
   241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241,
   241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241,
   241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241,
   241, 241, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   19, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 35, 3, 3,
   52, 4, 4, 4, 68, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241]
theorem tabled (f : Nat → Nat) (a : BitVec 8) : ((((List.range 256).map f)[a.toNat]?).getD 0) = f a.toNat := by
  rw [List.getElem?_map, List.getElem?_range a.isLt]; rfl
theorem firsts_eq (a : BitVec 8) : (firsts[a.toNat]?).getD 0 = first a.toNat := by
  rw [show firsts = (List.range 256).map first by decide +kernel]; exact tabled first a

theorem getD_cons (a : BitVec 8) (r : Text) : ((a :: r)[(Int.toNat 0)]?).getD 0 = a := rfl

theorem entry (t c : List Nat) (n i : Nat) (h : t.take n = c) (k : i < n) : (t[i]?).getD 0 = (c[i]?).getD 0 := by
  rw [← h, List.getElem?_take_of_lt k]

set_option maxRecDepth 100000 in
theorem first_cases (a : Nat) (h : a < 256) :
    (a < 128 ∧ first a = 240) ∨ ((128 ≤ a ∧ a < 194 ∨ 244 < a) ∧ first a = 241) ∨ ((194 ≤ a ∧ a < 224) ∧ first a = 2) ∨
    (a = 224 ∧ first a = 19) ∨ ((224 < a ∧ a < 240 ∧ a ≠ 237) ∧ first a = 3) ∨ (a = 237 ∧ first a = 35) ∨
    (a = 240 ∧ first a = 52) ∨ ((240 < a ∧ a < 244) ∧ first a = 4) ∨ (a = 244 ∧ first a = 68) := by
  revert a; decide

theorem decode_getD (s : Text) (i : Nat) : (s[i]?.map BitVec.toNat |>.getD 0) = ((s[i]?).getD 0).toNat := by
  cases s[i]? <;> rfl
theorem beyond (s : Text) (i : Nat) (h : (s.length : Int) ≤ i) : ((s[i]?).getD 0).toNat = 0 := by
  rw [List.getElem?_eq_none (by omega)]; rfl

/-- Go's checks after the first byte, for a character of n bytes whose second byte
must be from low to high. -/
theorem checked {O : Type} (done : Int × Int → O) (panic : O) (s : Text) (n : Int) (low high : BitVec 8) (lo hi : Nat) (hlo : low.toNat = lo) (hhi : high.toNat = hi) (some : 0 < s.length)
    (h : let a := ((s[0]?).getD 0).toNat
      (n = 2 ∧ (194 ≤ a ∧ a < 224) ∧ lo = 128 ∧ hi = 191) ∨ (n = 3 ∧ a = 224 ∧ lo = 160 ∧ hi = 191) ∨
      (n = 3 ∧ (224 < a ∧ a < 240 ∧ a ≠ 237) ∧ lo = 128 ∧ hi = 191) ∨ (n = 3 ∧ a = 237 ∧ lo = 128 ∧ hi = 159) ∨
      (n = 4 ∧ a = 240 ∧ lo = 144 ∧ hi = 191) ∨ (n = 4 ∧ (240 < a ∧ a < 244) ∧ lo = 128 ∧ hi = 191) ∨
      (n = 4 ∧ a = 244 ∧ lo = 128 ∧ hi = 143)) :
    (if (s.length : Int) < n then done ((65533 : Int), 1) else
      (if 0 ≤ 1 ∧ 1 < (s.length : Int) then (if (s[(Int.toNat 1)]?).getD 0 < low then done ((65533 : Int), 1) else
        (if high < (s[(Int.toNat 1)]?).getD 0 then done ((65533 : Int), 1) else
          (if n ≤ 2 then done (((((s[(Int.toNat 0)]?).getD 0).toNat % 32 * 64 + ((s[(Int.toNat 1)]?).getD 0).toNat % 64 : Nat) : Int), 2) else
            (if 0 ≤ 2 ∧ 2 < (s.length : Int) then (if (s[(Int.toNat 2)]?).getD 0 < 128 then done ((65533 : Int), 1) else
              (if 191 < (s[(Int.toNat 2)]?).getD 0 then done ((65533 : Int), 1) else
                (if n ≤ 3 then done (((((s[(Int.toNat 0)]?).getD 0).toNat % 16 * 4096 + ((s[(Int.toNat 1)]?).getD 0).toNat % 64 * 64 + ((s[(Int.toNat 2)]?).getD 0).toNat % 64 : Nat) : Int), 3) else
                  (if 0 ≤ 3 ∧ 3 < (s.length : Int) then (if (s[(Int.toNat 3)]?).getD 0 < 128 then done ((65533 : Int), 1) else
                    (if 191 < (s[(Int.toNat 3)]?).getD 0 then done ((65533 : Int), 1) else
                      done (((((s[(Int.toNat 0)]?).getD 0).toNat % 8 * 262144 + ((s[(Int.toNat 1)]?).getD 0).toNat % 64 * 4096 + ((s[(Int.toNat 2)]?).getD 0).toNat % 64 * 64 + ((s[(Int.toNat 3)]?).getD 0).toNat % 64 : Nat) : Int), 4)))
                  else panic)))) else panic)))) else panic)) = done (((decode s).1 : Int), ((decode s).2 : Int)) := by
  have i0 : Int.toNat 0 = 0 := rfl
  have i1 : Int.toNat 1 = 1 := rfl
  have i2 : Int.toNat 2 = 2 := rfl
  have i3 : Int.toNat 3 = 3 := rfl
  have b1 := beyond s 1
  have b2 := beyond s 2
  have b3 := beyond s 3
  have ne : s.isEmpty = false := by cases s with | nil => simp at some | cons => rfl
  have k1 : (128 : BitVec 8).toNat = 128 := rfl
  have k2 : (191 : BitVec 8).toNat = 191 := rfl
  have e : decode s = decode s := rfl
  conv at e => rhs; unfold decode
  simp only [decode_getD, ne, Bool.false_eq_true, if_false] at e
  simp only [i0, i1, i2, i3, BitVec.lt_def, hlo, hhi, k1, k2] at h ⊢
  generalize ((s[0]?).getD 0).toNat = a at *
  generalize ((s[1]?).getD 0).toNat = b at *
  generalize ((s[2]?).getD 0).toNat = c at *
  generalize ((s[3]?).getD 0).toNat = d at *
  generalize s.length = l at *
  generalize decode s = r at *
  clear hlo hhi ne
  rw [if_neg (by omega)] at e
  rcases h with h | h | h | h | h | h | h <;> obtain ⟨e1, h, e2, e3⟩ := h
  all_goals
    have bad : ∀ p : ¬ (194 ≤ a ∧ a < 224 ∧ 128 ≤ b ∧ b < 192) ∧ ¬ (224 ≤ a ∧ a < 240 ∧ (128 ≤ b ∧ b < 192) ∧ (128 ≤ c ∧ c < 192) ∧ (a ≠ 224 ∨ b ≥ 160) ∧ (a ≠ 237 ∨ b < 160)) ∧
        ¬ (240 ≤ a ∧ a ≤ 244 ∧ (128 ≤ b ∧ b < 192) ∧ (128 ≤ c ∧ c < 192) ∧ (128 ≤ d ∧ d < 192) ∧ (a ≠ 240 ∨ b ≥ 144) ∧ (a ≠ 244 ∨ b < 144)), done (65533, 1) = done ((r.1 : Int), (r.2 : Int)) := by
      intro p; rw [if_neg p.1, if_neg p.2.1, if_neg p.2.2] at e; rw [e]; rfl
    by_cases q1 : (l : Int) < n
    · rw [if_pos q1]; exact bad (by omega)
    rw [if_neg q1, if_pos (by omega)]
    by_cases q2 : b < lo
    · rw [if_pos q2]; exact bad (by omega)
    rw [if_neg q2]
    by_cases q3 : hi < b
    · rw [if_pos q3]; exact bad (by omega)
    rw [if_neg q3]
    by_cases q4 : n ≤ 2
    · rw [if_pos q4]; rw [if_pos (by omega)] at e; rw [e]; rfl
    rw [if_neg q4, if_pos (by omega)]
    by_cases q5 : c < 128
    · rw [if_pos q5]; exact bad (by omega)
    rw [if_neg q5]
    by_cases q6 : 191 < c
    · rw [if_pos q6]; exact bad (by omega)
    rw [if_neg q6]
    by_cases q7 : n ≤ 3
    · rw [if_pos q7]; rw [if_neg (by omega), if_pos (by omega)] at e; rw [e]; rfl
    rw [if_neg q7, if_pos (by omega)]
    by_cases q8 : d < 128
    · rw [if_pos q8]; exact bad (by omega)
    rw [if_neg q8]
    by_cases q9 : 191 < d
    · rw [if_pos q9]; exact bad (by omega)
    rw [if_neg q9]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)] at e; rw [e]; rfl

set_option maxHeartbeats 1000000 in
theorem go_decode {O : Type} (w : Nat) (hw : w = 64 ∨ w = 32) (t0 t1 t2 : List Nat) (done : Int × Int → O) (panic : O) (s : Text)
    (h0 : ∀ a : BitVec 8, (t0[a.toNat]?).getD 0 = first a.toNat)
    (h1 : t1.take 5 = [128, 160, 128, 144, 128]) (h2 : t2.take 5 = [191, 191, 159, 191, 143]) :
    goDecode w t0 t1 t2 done panic s
      = done (((decode s).1 : Int), ((decode s).2 : Int)) := by
  cases s with
  | nil => rfl
  | cons a r =>
  unfold goDecode
  simp only [two, three, four, getD_cons, h0]
  have la := a.isLt
  have p0 : (0 : Nat) ≤ 0 ∧ (0 : Int) < ((a :: r).length : Int) := ⟨Nat.le_refl _, by simp only [List.length_cons]; omega⟩
  have p1 : ¬ ((a :: r).length : Int) < 1 := by simp only [List.length_cons]; omega
  simp only [if_pos p0, if_neg p1]
  have size : ∀ n : Nat, n < 8 → (BitVec.ofNat w n).toInt = (n : Int) := by
    rcases hw with rfl | rfl <;> decide
  have size8 : ∀ v : Nat, (BitVec.ofNat w (BitVec.ofNat 8 v &&& 7).toNat).toInt = ((v % 8 : Nat) : Int) := by
    intro v
    rw [size _ (by rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)), BitVec.toNat_and]
    congr 1; rw [show (7 : BitVec 8).toNat = 2 ^ 3 - 1 from rfl, mask, BitVec.toNat_ofNat]; omega
  have e0 : ((a :: r)[0]?.map BitVec.toNat |>.getD 0) = a.toNat := rfl
  rcases first_cases a.toNat (by omega) with ⟨ha, h⟩ | ⟨ha, h⟩ | h
  · rw [h, if_pos (by decide), unmasked]
    simp [decode, ha]
  · rw [h, if_pos (by decide), masked]
    simp only [decode, e0, List.isEmpty_cons, Bool.false_eq_true, if_false]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
  · have some : 0 < (a :: r).length := by simp only [List.length_cons]; omega
    rcases h with ⟨ha, h⟩ | ⟨ha, h⟩ | ⟨ha, h⟩ | ⟨ha, h⟩ | ⟨ha, h⟩ | ⟨ha, h⟩ | ⟨ha, h⟩ <;> rw [h, if_neg (by decide)] <;> simp only [size8]
    · exact checked done panic (a :: r) _ _ _ 128 191 (congrArg (·%256) (entry t1 _ 5 0 h1 (by decide))) (congrArg (·%256) (entry t2 _ 5 0 h2 (by decide))) some (Or.inl ⟨rfl, ha, rfl, rfl⟩)
    · exact checked done panic (a :: r) _ _ _ 160 191 (congrArg (·%256) (entry t1 _ 5 1 h1 (by decide))) (congrArg (·%256) (entry t2 _ 5 1 h2 (by decide))) some (Or.inr (Or.inl ⟨rfl, ha, rfl, rfl⟩))
    · exact checked done panic (a :: r) _ _ _ 128 191 (congrArg (·%256) (entry t1 _ 5 0 h1 (by decide))) (congrArg (·%256) (entry t2 _ 5 0 h2 (by decide))) some (Or.inr (Or.inr (Or.inl ⟨rfl, ha, rfl, rfl⟩)))
    · exact checked done panic (a :: r) _ _ _ 128 159 (congrArg (·%256) (entry t1 _ 5 2 h1 (by decide))) (congrArg (·%256) (entry t2 _ 5 2 h2 (by decide))) some (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ha, rfl, rfl⟩))))
    · exact checked done panic (a :: r) _ _ _ 144 191 (congrArg (·%256) (entry t1 _ 5 3 h1 (by decide))) (congrArg (·%256) (entry t2 _ 5 3 h2 (by decide))) some (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ha, rfl, rfl⟩)))))
    · exact checked done panic (a :: r) _ _ _ 128 191 (congrArg (·%256) (entry t1 _ 5 0 h1 (by decide))) (congrArg (·%256) (entry t2 _ 5 0 h2 (by decide))) some (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ha, rfl, rfl⟩))))))
    · exact checked done panic (a :: r) _ _ _ 128 143 (congrArg (·%256) (entry t1 _ 5 4 h1 (by decide))) (congrArg (·%256) (entry t2 _ 5 4 h2 (by decide))) some (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ha, rfl, rfl⟩))))))

/-! ### The other functions, as Vergo models them -/

set_option linter.unusedVariables false

/-- One pass of the search in Go's table of white space. -/
def tableStep {S : Type} (w : Nat) (next : Int → S) (done : Bool → S) (panic : S) (r_ : BitVec 16) (s0 : Int) : S :=
  (if (BitVec.ofInt w (1 + s0)).toInt < 5 then (if 0 ≤ (BitVec.ofInt w (1 + s0)).toInt ∧ (BitVec.ofInt w (1 + s0)).toInt < (([0, 0, 0, 0, 0] : List
    (BitVec 8)).length : Int) then (if r_ < ((fun key : Int => (if key = 0 then (160 : BitVec 16) else if key = 1 then (8192 : BitVec 16) else if
    key = 2 then (8232 : BitVec 16) else if key = 3 then (8239 : BitVec 16) else (12288 : BitVec 16) : BitVec 16)) (BitVec.ofInt w (1 + s0)).toInt)
    then (done false) else (if r_ ≤ ((fun key : Int => (if key = 0 then (5760 : BitVec 16) else if key = 1 then (8202 : BitVec 16) else if key = 2
    then (8233 : BitVec 16) else if key = 3 then (8287 : BitVec 16) else (12288 : BitVec 16) : BitVec 16)) (BitVec.ofInt w (1 + s0)).toInt) then (if
    ((fun key : Int => (if key = 0 then (5600 : BitVec 16) else if key = 1 then (1 : BitVec 16) else if key = 2 then (1 : BitVec 16) else if key = 3
    then (48 : BitVec 16) else (1 : BitVec 16) : BitVec 16)) (BitVec.ofInt w (1 + s0)).toInt) = (1 : BitVec 16) then (done true) else (if ((fun key
    : Int => (if key = 0 then (5600 : BitVec 16) else if key = 1 then (1 : BitVec 16) else if key = 2 then (1 : BitVec 16) else if key = 3 then (48
    : BitVec 16) else (1 : BitVec 16) : BitVec 16)) (BitVec.ofInt w (1 + s0)).toInt) ≠ 0 then (done (decide (((r_ - ((fun key : Int => (if key = 0
    then (160 : BitVec 16) else if key = 1 then (8192 : BitVec 16) else if key = 2 then (8232 : BitVec 16) else if key = 3 then (8239 : BitVec 16)
    else (12288 : BitVec 16) : BitVec 16)) (BitVec.ofInt w (1 + s0)).toInt)) % ((fun key : Int => (if key = 0 then (5600 : BitVec 16) else if key =
    1 then (1 : BitVec 16) else if key = 2 then (1 : BitVec 16) else if key = 3 then (48 : BitVec 16) else (1 : BitVec 16) : BitVec 16))
    (BitVec.ofInt w (1 + s0)).toInt)) = (0 : BitVec 16)))) else panic)) else (next (BitVec.ofInt w (1 + s0)).toInt))) else panic) else (done false))

/-- Go's check for white space outside Latin-1. -/
def wide {S : Type} (done : Bool → S) (call : BitVec 16 → (Bool → S) → S) (r : Int) : S :=
  (if (BitVec.ofInt 32 r) ≤ (BitVec.ofNat 32 ((12288 : BitVec 16) : BitVec 16).toNat) then (call (BitVec.ofInt 16 r) (fun bound0 => (done bound0)))
    else (done false))

/-- The model of unicode.IsSpace. -/
def goSpace {S : Type} (done : Bool → S) (call : Int → (Bool → S) → S) (r : Int) : S :=
  (if (BitVec.ofInt 32 r) ≤ 255 then (if r = (9 : Int) then (done true) else (if r = (10 : Int) then (done true) else (if r = (11 : Int) then (done
    true) else (if r = (12 : Int) then (done true) else (if r = (13 : Int) then (done true) else (if r = (32 : Int) then (done true) else (if r =
    (133 : Int) then (done true) else (if r = (160 : Int) then (done true) else (done false))))))))) else (call r (fun bound0 => (done bound0))))

/-- One pass of strings.indexFunc. -/
def indexStep {S : Type} (next done : Int → S) (call : Int → (Bool → S) → S) (s : Text) (truth : Bool) (s0 : Int) : S :=
  (if s0 < (s.length : Int) then (call (runeAt s s0) (fun bound0 => (if bound0 = truth then (done s0) else (next (nextOffset s s0))))) else (done
    (-1)))

/-- The model of strings.TrimLeftFunc. -/
def leftCut {S : Type} (done : Text → S) (panic : S) (call : Text → (Int → S) → S) (s_ : Text) : S :=
  (call s_ (fun bound0 => (if bound0 = (-1) then (done ([] : List (BitVec 8))) else (if 0 ≤ bound0 ∧ bound0 ≤ (s_.length : Int) ∧ (s_.length : Int)
    ≤ (s_.length : Int) then (done ((s_.take (Int.toNat (s_.length : Int))).drop (Int.toNat bound0))) else panic))))

/-- The model of utf8.DecodeRuneInString. -/
def goRune {O : Type} (done : Int × Int → O) (panic : O) (call : Text → (Int × Int → O) → O) (s : Text) : O :=
  (if s ≠ ([] : List (BitVec 8)) then (if 0 ≤ 0 ∧ 0 < (s.length : Int) then (if ((s[(Int.toNat 0)]?).getD 0) < 128 then (if 0 ≤ 0 ∧ 0 < (s.length :
    Int) then (done ((BitVec.ofNat 32 ((s[(Int.toNat 0)]?).getD 0).toNat).toInt, 1)) else panic) else (call s (fun bound0 => (done (bound0.1,
    bound0.2))))) else panic) else (call s (fun bound1 => (done (bound1.1, bound1.2)))))

/-- One pass of utf8.DecodeLastRuneInString. -/
  def lastStep {S : Type} (w : Nat) (next : Int → Int → Int → S) (done : Int → Int → S) (panic : S) (call : Text → (Int × Int → S) → S) (s_ : Text)
    (s0 s1 s2 : Int) : S :=
  (if s0 ≥ s2 then (if 0 ≤ s0 ∧ s0 < (s_.length : Int) then (if (decide ((((s_[s0.toNat]?).getD 0) &&& 192) ≠ 128)) then (if s0 < 0 then (if 0 ≤ 0 ∧
    0 ≤ s1 ∧ s1 ≤ (s_.length : Int) then (call ((s_.take (Int.toNat s1)).drop (Int.toNat 0)) (fun bound0 => (if (BitVec.ofInt w (0 +
    bound0.2)).toInt ≠ s1 then (done (65533 : Int) 1) else (done bound0.1 bound0.2)))) else panic) else (if 0 ≤ s0 ∧ s0 ≤ s1 ∧ s1 ≤ (s_.length :
    Int) then (call ((s_.take (Int.toNat s1)).drop (Int.toNat s0)) (fun bound1 => (if (BitVec.ofInt w (s0 + bound1.2)).toInt ≠ s1 then (done (65533
    : Int) 1) else (done bound1.1 bound1.2)))) else panic)) else (next (BitVec.ofInt w (s0 - 1)).toInt s1 s2)) else panic) else (if s0 < 0 then (if
    0 ≤ 0 ∧ 0 ≤ s1 ∧ s1 ≤ (s_.length : Int) then (call ((s_.take (Int.toNat s1)).drop (Int.toNat 0)) (fun bound2 => (if (BitVec.ofInt w (0 +
    bound2.2)).toInt ≠ s1 then (done (65533 : Int) 1) else (done bound2.1 bound2.2)))) else panic) else (if 0 ≤ s0 ∧ s0 ≤ s1 ∧ s1 ≤ (s_.length :
    Int) then (call ((s_.take (Int.toNat s1)).drop (Int.toNat s0)) (fun bound3 => (if (BitVec.ofInt w (s0 + bound3.2)).toInt ≠ s1 then (done (65533
    : Int) 1) else (done bound3.1 bound3.2)))) else panic)))

/-- What it does before its loop. -/
def lastEntry {S : Type} (w : Nat) (next : Int → Int → Int → S) (done : Int → Int → S) (panic : S) (s_ : Text) : S :=
  (if (s_.length : Int) = 0 then (done (65533 : Int) 0) else (if 0 ≤ (BitVec.ofInt w ((s_.length : Int) - 1)).toInt ∧ (BitVec.ofInt w ((s_.length :
    Int) - 1)).toInt < (s_.length : Int) then (if (BitVec.ofNat 32 ((s_[(BitVec.ofInt w ((s_.length : Int) - 1)).toInt.toNat]?).getD 0).toNat).toInt
    < (128 : Int) then (done (BitVec.ofNat 32 ((s_[(BitVec.ofInt w ((s_.length : Int) - 1)).toInt.toNat]?).getD 0).toNat).toInt 1) else (next
    (BitVec.ofInt w ((BitVec.ofInt w ((s_.length : Int) - 1)).toInt - 1)).toInt (s_.length : Int) (max (BitVec.ofInt w ((s_.length : Int) -
    4)).toInt 0))) else panic))

/-- One pass of strings.lastIndexFunc. -/
  def lastIndexStep {S : Type} (w : Nat) (next done : Int → S) (panic : S) (call : Text → (Int × Int → S) → S) (call₂ : Int → (Bool → S) → S) (s_ :
    Text) (truth : Bool) (s0 : Int) : S :=
  (if s0 > 0 then (if 0 ≤ 0 ∧ 0 ≤ s0 ∧ s0 ≤ (s_.length : Int) then (call ((s_.take (Int.toNat s0)).drop (Int.toNat 0)) (fun bound1 => (call₂
    bound1.1 (fun bound0 => (if bound0 = truth then (done (BitVec.ofInt w (s0 - bound1.2)).toInt) else (next (BitVec.ofInt w (s0 -
    bound1.2)).toInt)))))) else panic) else (done (-1)))

/-- The model of strings.TrimRightFunc. -/
def rightCut {S : Type} (w : Nat) (done : Text → S) (panic : S) (call : Text → (Int → S) → S) (call₂ : Text → (Int × Int → S) → S) (s_ : Text) : S :=
  (call s_ (fun bound0 => (if bound0 ≥ 0 then (if 0 ≤ bound0 ∧ bound0 ≤ (s_.length : Int) ∧ (s_.length : Int) ≤ (s_.length : Int) then (call₂
    ((s_.take (Int.toNat (s_.length : Int))).drop (Int.toNat bound0)) (fun bound1 => (if 0 ≤ 0 ∧ 0 ≤ (BitVec.ofInt w (bound0 + bound1.2)).toInt ∧
    (BitVec.ofInt w (bound0 + bound1.2)).toInt ≤ (s_.length : Int) then (done ((s_.take (Int.toNat (BitVec.ofInt w (bound0 + bound1.2)).toInt)).drop
    (Int.toNat 0))) else panic))) else panic) else (if 0 ≤ 0 ∧ 0 ≤ (BitVec.ofInt w (1 + bound0)).toInt ∧ (BitVec.ofInt w (1 + bound0)).toInt ≤
    (s_.length : Int) then (done ((s_.take (Int.toNat (BitVec.ofInt w (1 + bound0)).toInt)).drop (Int.toNat 0))) else panic))))

/-- The model of strings.TrimFunc. -/
def cutBoth {S : Type} (done : Text → S) (call call₂ : Text → (Text → S) → S) (s : Text) : S :=
  (call s (fun bound1 => (call₂ bound1 (fun bound0 => (done bound0)))))

/-- One pass of strings.TrimSpace. -/
  def trimStep {S : Type} (w : Nat) (table : List Nat) (next : Bool → Text → Int → Text → Int → Int → S) (done : Text → S) (panic : S) (call call₂ :
    Text → (Text → S) → S) (s0 : Bool) (s1 : Text) (s2 : Int) (s3 : Text) (s4 s5 : Int) : S :=
  (if s0 then (if s2 ≥ 0 then (if 0 ≤ s2 ∧ s2 < (s1.length : Int) then (if ((s1[s2.toNat]?).getD 0) ≥ 128 then (if 0 ≤ 0 ∧ 0 ≤ (BitVec.ofInt w (1 +
    s2)).toInt ∧ (BitVec.ofInt w (1 + s2)).toInt ≤ (s1.length : Int) then (call₂ ((s1.take (Int.toNat (BitVec.ofInt w (1 + s2)).toInt)).drop
    (Int.toNat 0)) (fun bound0 => (done bound0))) else panic) else (if (BitVec.ofNat 8 ((table[((s1[s2.toNat]?).getD 0).toNat]?).getD 0)) = 0 then
    (if 0 ≤ 0 ∧ 0 ≤ (BitVec.ofInt w (1 + s2)).toInt ∧ (BitVec.ofInt w (1 + s2)).toInt ≤ (s1.length : Int) then (done ((s1.take (Int.toNat
    (BitVec.ofInt w (1 + s2)).toInt)).drop (Int.toNat 0))) else panic) else (next true s1 (BitVec.ofInt w (s2 - 1)).toInt s3 s4 s5))) else panic)
    else (next false s1 s5 s3 s4 0)) else (if (BitVec.ofInt w (1 + s2)).toInt < s4 then (if 0 ≤ (BitVec.ofInt w (1 + s2)).toInt ∧ (BitVec.ofInt w (1
    + s2)).toInt < (s3.length : Int) then (if ((s3[(BitVec.ofInt w (1 + s2)).toInt.toNat]?).getD 0) ≥ 128 then (if 0 ≤ (BitVec.ofInt w (1 +
    s2)).toInt ∧ (BitVec.ofInt w (1 + s2)).toInt ≤ (s1.length : Int) ∧ (s1.length : Int) ≤ (s1.length : Int) then (call ((s1.take (Int.toNat
    (s1.length : Int))).drop (Int.toNat (BitVec.ofInt w (1 + s2)).toInt)) (fun bound1 => (done bound1))) else panic) else (if (BitVec.ofNat 8
    ((table[((s3[(BitVec.ofInt w (1 + s2)).toInt.toNat]?).getD 0).toNat]?).getD 0)) ≠ 0 then (next false s1 (BitVec.ofInt w (1 + s2)).toInt s3 s4 0)
    else (if 0 ≤ (BitVec.ofInt w (1 + s2)).toInt ∧ (BitVec.ofInt w (1 + s2)).toInt ≤ (s1.length : Int) ∧ (s1.length : Int) ≤ (s1.length : Int) then
    (next true ((s1.take (Int.toNat (s1.length : Int))).drop (Int.toNat (BitVec.ofInt w (1 + s2)).toInt)) (BitVec.ofInt w ((((s1.take (Int.toNat
    (s1.length : Int))).drop (Int.toNat (BitVec.ofInt w (1 + s2)).toInt)).length : Int) - 1)).toInt s3 s4 (BitVec.ofInt w (1 + s2)).toInt) else
    panic))) else panic) else (done ([] : List (BitVec 8)))))

/-! ### The result -/

/-- The byte at an index, 0 past the end. -/
def nth (s : Text) (i : Nat) : Nat := ((s[i]?).getD 0).toNat

/-- White space of one, two and three bytes. -/
def one (a : Nat) : Bool := decide (9 ≤ a ∧ a ≤ 13 ∨ a = 32)
def duo (a b : Nat) : Bool := decide (a = 194 ∧ (b = 133 ∨ b = 160))
def trio (a b c : Nat) : Bool := decide (a = 225 ∧ b = 154 ∧ c = 128 ∨ a = 226 ∧ b = 128 ∧ (128 ≤ c ∧ c ≤ 138 ∨ c = 168 ∨ c = 169 ∨ c = 175) ∨
  a = 226 ∧ b = 129 ∧ c = 159 ∨ a = 227 ∧ b = 128 ∧ c = 128)

/-- The length of the white space character at the start of a string, else 0. -/
def gap (s : Text) : Nat :=
  if one (nth s 0) then 1 else if duo (nth s 0) (nth s 1) then 2 else if trio (nth s 0) (nth s 1) (nth s 2) then 3 else 0
/-- The same at the end of a string whose reverse is given. -/
def back (s : Text) : Nat :=
  if one (nth s 0) then 1 else if duo (nth s 1) (nth s 0) then 2 else if trio (nth s 2) (nth s 1) (nth s 0) then 3 else 0

/-- Drops white space characters at the start. -/
def strip (g : Text → Nat) : Nat → Text → Text
  | 0, s => s
  | n+1, s => if g s = 0 then s else strip g n (s.drop (g s))

def drops (g : Text → Nat) (s : Text) : Text := strip g s.length s
def lead (s : Text) : Text := drops gap s
def tail (s : Text) : Text := (drops back s.reverse).reverse
/-- What strings.TrimSpace returns. -/
def trim (s : Text) : Text := tail (lead s)

/-- White space as unicode.IsSpace defines it. -/
def space (r : Nat) : Bool := decide (9 ≤ r ∧ r ≤ 13 ∨ r = 32 ∨ r = 133 ∨ r = 160 ∨ r = 5760 ∨ 8192 ≤ r ∧ r ≤ 8202 ∨ r = 8232 ∨ r = 8233 ∨ r = 8239 ∨ r = 8287 ∨ r = 12288)

theorem nth_lt (s : Text) (i : Nat) : nth s i < 256 := ((s[i]?).getD 0).isLt
theorem nth_past (s : Text) (i : Nat) (h : s.length ≤ i) : nth s i = 0 := by
  unfold nth; rw [List.getElem?_eq_none h]; rfl
theorem nth_drop (s : Text) (i j : Nat) : nth (s.drop i) j = nth s (i + j) := by simp [nth]
theorem nth_take (s : Text) (i j : Nat) (h : j < i) : nth (s.take i) j = nth s j := by simp [nth, h]
theorem nth_reverse (s : Text) (i : Nat) (h : i < s.length) : nth s.reverse i = nth s (s.length - 1 - i) := by
  unfold nth; rw [List.getElem?_reverse h]
theorem nth_append (s t : Text) (i : Nat) : nth (s ++ t) i = if i < s.length then nth s i else nth t (i - s.length) := by
  unfold nth; rw [List.getElem?_append]; split <;> rfl

/-- The decoder in terms of bytes. -/
theorem decode_nth (s : Text) (h : 0 < s.length) : decode s =
    if nth s 0 < 128 then (nth s 0, 1)
    else if 194 ≤ nth s 0 ∧ nth s 0 < 224 ∧ 128 ≤ nth s 1 ∧ nth s 1 < 192 then ((nth s 0 % 32) * 64 + nth s 1 % 64, 2)
    else if 224 ≤ nth s 0 ∧ nth s 0 < 240 ∧ (128 ≤ nth s 1 ∧ nth s 1 < 192) ∧ (128 ≤ nth s 2 ∧ nth s 2 < 192) ∧
        (nth s 0 ≠ 224 ∨ nth s 1 ≥ 160) ∧ (nth s 0 ≠ 237 ∨ nth s 1 < 160) then
      ((nth s 0 % 16) * 4096 + (nth s 1 % 64) * 64 + nth s 2 % 64, 3)
    else if 240 ≤ nth s 0 ∧ nth s 0 ≤ 244 ∧ (128 ≤ nth s 1 ∧ nth s 1 < 192) ∧ (128 ≤ nth s 2 ∧ nth s 2 < 192) ∧ (128 ≤ nth s 3 ∧ nth s 3 < 192) ∧
        (nth s 0 ≠ 240 ∨ nth s 1 ≥ 144) ∧ (nth s 0 ≠ 244 ∨ nth s 1 < 144) then
      ((nth s 0 % 8) * 262144 + (nth s 1 % 64) * 4096 + (nth s 2 % 64) * 64 + nth s 3 % 64, 4)
    else (65533, 1) := by
  have ne : s.isEmpty = false := by cases s with | nil => simp at h | cons => rfl
  conv => lhs; unfold decode
  simp only [decode_getD, ne, Bool.false_eq_true, if_false]; rfl

theorem gap_cases (s : Text) : (gap s = 1 ∧ one (nth s 0) = true) ∨ (gap s = 2 ∧ duo (nth s 0) (nth s 1) = true) ∨
    (gap s = 3 ∧ trio (nth s 0) (nth s 1) (nth s 2) = true) ∨ (gap s = 0 ∧ one (nth s 0) = false ∧ duo (nth s 0) (nth s 1) = false ∧ trio (nth s 0) (nth s 1) (nth s 2) = false) := by
  unfold gap
  cases one (nth s 0) <;> cases duo (nth s 0) (nth s 1) <;> cases trio (nth s 0) (nth s 1) (nth s 2) <;> decide
theorem back_cases (s : Text) : (back s = 1 ∧ one (nth s 0) = true) ∨ (back s = 2 ∧ duo (nth s 1) (nth s 0) = true) ∨
    (back s = 3 ∧ trio (nth s 2) (nth s 1) (nth s 0) = true) ∨ (back s = 0 ∧ one (nth s 0) = false ∧ duo (nth s 1) (nth s 0) = false ∧ trio (nth s 2) (nth s 1) (nth s 0) = false) := by
  unfold back
  cases one (nth s 0) <;> cases duo (nth s 1) (nth s 0) <;> cases trio (nth s 2) (nth s 1) (nth s 0) <;> decide

theorem gap_le (s : Text) : gap s ≤ s.length := by
  have p0 := nth_past s 0; have p1 := nth_past s 1; have p2 := nth_past s 2
  rcases gap_cases s with ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, _⟩ <;> rw [e] <;> (try simp only [one, duo, trio, decide_eq_true_eq] at h) <;> omega
theorem back_le (s : Text) : back s ≤ s.length := by
  have p0 := nth_past s 0; have p1 := nth_past s 1; have p2 := nth_past s 2
  rcases back_cases s with ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, _⟩ <;> rw [e] <;> (try simp only [one, duo, trio, decide_eq_true_eq] at h) <;> omega

/-- The first character is white space exactly when `gap` says so. -/
theorem decode_gap (s : Text) (h : 0 < s.length) : space (decode s).1 = decide (gap s ≠ 0) ∧ (gap s ≠ 0 → (decode s).2 = gap s) := by
  rw [decode_nth s h]
  have l0 := nth_lt s 0; have l1 := nth_lt s 1; have l2 := nth_lt s 2; have l3 := nth_lt s 3
  have g := gap_cases s
  simp only [one, duo, trio, decide_eq_true_eq, decide_eq_false_iff_not] at g
  generalize gap s = g at *
  generalize nth s 0 = a at *; generalize nth s 1 = b at *; generalize nth s 2 = c at *; generalize nth s 3 = d at *
  rcases g with ⟨rfl, g⟩ | ⟨rfl, g⟩ | ⟨rfl, g⟩ | ⟨rfl, g1, g2, g3⟩
  · rw [if_pos (by omega)]; refine ⟨?_, fun _ => rfl⟩
    unfold space; rw [decide_eq_decide]; omega
  · obtain ⟨rfl, rfl | rfl⟩ := g <;> exact ⟨rfl, fun _ => rfl⟩
  · rcases g with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, g⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, fun _ => rfl⟩
    · rw [if_neg (by decide), if_neg (by decide), if_pos (by omega)]
      refine ⟨?_, fun _ => rfl⟩
      unfold space; rw [decide_eq_decide]; clear l0 l1 l3; omega
    · exact ⟨rfl, fun _ => rfl⟩
    · exact ⟨rfl, fun _ => rfl⟩
  · refine ⟨?_, fun h => absurd rfl h⟩
    rw [show decide ((0 : Nat) ≠ 0) = false from rfl]
    by_cases q1 : a < 128
    · rw [if_pos q1]; simp only [space, decide_eq_false_iff_not]; clear g2 g3 l0 l1 l2 l3; omega
    rw [if_neg q1]
    by_cases q2 : 194 ≤ a ∧ a < 224 ∧ 128 ≤ b ∧ b < 192
    · rw [if_pos q2]; simp only [space, decide_eq_false_iff_not]; clear g1 g3
      intro hs
      have : (a % 32) * 64 + b % 64 = 133 ∨ (a % 32) * 64 + b % 64 = 160 := by omega
      exact g2 (by omega)
    rw [if_neg q2]
    by_cases q3 : 224 ≤ a ∧ a < 240 ∧ (128 ≤ b ∧ b < 192) ∧ (128 ≤ c ∧ c < 192) ∧ (a ≠ 224 ∨ b ≥ 160) ∧ (a ≠ 237 ∨ b < 160)
    · rw [if_pos q3]; simp only [space, decide_eq_false_iff_not]; clear g1 g2
      obtain ⟨k1, k2, ⟨k3, k4⟩, ⟨k5, k6⟩, k7, k8⟩ := q3
      intro hs
      apply g3
      have a' : 224 ≤ a := k1
      clear q1 q2 g3
      obtain ⟨x, rfl⟩ : ∃ x, a = 224 + x := ⟨a - 224, by omega⟩
      obtain ⟨y, rfl⟩ : ∃ y, b = 128 + y := ⟨b - 128, by omega⟩
      obtain ⟨z, rfl⟩ : ∃ z, c = 128 + z := ⟨c - 128, by omega⟩
      rw [show (224 + x) % 16 = x by omega, show (128 + y) % 64 = y by omega, show (128 + z) % 64 = z by omega] at hs
      have low : 2048 ≤ x * 4096 + y * 64 + z := by omega
      have hy : y < 64 := by omega
      have hz : z < 64 := by omega
      clear k1 k2 k3 k4 k5 k6 k7 k8 l0 l1 l2 l3 a'
      rcases hs with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exact Or.inl ⟨by omega, by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega, Or.inl (by omega)⟩)
      · exact Or.inr (Or.inl ⟨by omega, by omega, Or.inr (Or.inl (by omega))⟩)
      · exact Or.inr (Or.inl ⟨by omega, by omega, Or.inr (Or.inr (Or.inl (by omega)))⟩)
      · exact Or.inr (Or.inl ⟨by omega, by omega, Or.inr (Or.inr (Or.inr (by omega)))⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
    rw [if_neg q3]; clear g1 g2 g3 q3 q2
    split
    · rename_i q4
      have big : 65536 ≤ (a % 8) * 262144 + (b % 64) * 4096 + (c % 64) * 64 + d % 64 := by
        obtain ⟨k1, k2, ⟨k3, k4⟩, -, -, k5, -⟩ := q4
        clear l0 l1 l2 l3 q1
        rcases Nat.lt_or_ge 240 a with k | k
        · have : 1 ≤ a % 8 := by omega
          omega
        · have : 16 ≤ b % 64 := by omega
          omega
      simp only [space, decide_eq_false_iff_not]
      generalize (a % 8) * 262144 + (b % 64) * 4096 + (c % 64) * 64 + d % 64 = v at *
      clear l0 l1 l2 l3 q1 q4; omega
    · rfl

theorem decode_size (s : Text) (h : 0 < s.length) : 1 ≤ (decode s).2 ∧ (decode s).2 ≤ 4 ∧ (decode s).2 ≤ s.length ∧ (decode s).1 ≤ 1114111 := by
  have p1 := nth_past s 1; have p2 := nth_past s 2; have p3 := nth_past s 3
  have l0 := nth_lt s 0
  rw [decode_nth s h]
  repeat' split
  all_goals (simp only []; omega)

/-- A character does not change when bytes follow it that cannot continue it. -/
theorem decode_append (x q : Text) (h : 0 < x.length) (w : (decode x).2 = x.length ∨ x.length = 1) (stop : nth q 0 < 128 ∨ 192 ≤ nth q 0) :
    (decode (x ++ q)).2 = x.length := by
  have e := decode_nth x h
  have hh : 0 < (x ++ q).length := by simp only [List.length_append]; omega
  rw [decode_nth _ hh]
  have p1 := nth_past x 1; have p2 := nth_past x 2; have p3 := nth_past x 3
  have b := decode_size x h
  have n0 : nth (x ++ q) 0 = nth x 0 := by rw [nth_append, if_pos h]
  have n1 : 1 < x.length → nth (x ++ q) 1 = nth x 1 := fun k => by rw [nth_append, if_pos k]
  have n2 : 2 < x.length → nth (x ++ q) 2 = nth x 2 := fun k => by rw [nth_append, if_pos k]
  have n3 : 3 < x.length → nth (x ++ q) 3 = nth x 3 := fun k => by rw [nth_append, if_pos k]
  have m1 : x.length = 1 → nth (x ++ q) 1 = nth q 0 := fun k => by rw [nth_append, if_neg (by omega), k]
  rw [n0]
  generalize nth (x ++ q) 1 = b' at *; generalize nth (x ++ q) 2 = c' at *; generalize nth (x ++ q) 3 = d' at *
  generalize nth x 0 = a at *; generalize nth x 1 = b at *; generalize nth x 2 = c at *; generalize nth x 3 = d at *
  generalize x.length = n at *; generalize nth q 0 = k at *; generalize decode x = r at *
  rcases Nat.lt_or_ge 1 n with one | one
  · have w' : r.2 = n := by omega
    have n1 := n1 one
    by_cases q1 : a < 128
    · rw [if_pos q1] at e; rw [e] at w'; simp only [] at w'; omega
    rw [if_neg q1] at e ⊢; subst n1
    by_cases q2 : 194 ≤ a ∧ a < 224 ∧ 128 ≤ b' ∧ b' < 192
    · rw [if_pos q2] at e ⊢; rw [e] at w'; exact w'
    rw [if_neg q2] at e ⊢
    rcases Nat.lt_or_ge 2 n with two | two
    · have n2 := n2 two; subst n2
      by_cases q3 : 224 ≤ a ∧ a < 240 ∧ (128 ≤ b' ∧ b' < 192) ∧ (128 ≤ c' ∧ c' < 192) ∧ (a ≠ 224 ∨ b' ≥ 160) ∧ (a ≠ 237 ∨ b' < 160)
      · rw [if_pos q3] at e ⊢; rw [e] at w'; exact w'
      rw [if_neg q3] at e ⊢
      by_cases three : 3 < n
      · rw [n3 three]; rw [← e]; exact w'
      · rw [p3 (by omega), if_neg (by omega)] at e; rw [e] at w'; simp only [] at w'; omega
    · rw [p2 (by omega), p3 (by omega), if_neg (by omega), if_neg (by omega)] at e; rw [e] at w'; simp only [] at w'; omega
  · have : n = 1 := by omega
    have m1 := m1 this
    subst this
    clear e p1 p2 p3 n1 n2 n3 w
    repeat' split
    all_goals (first | rfl | omega)
theorem strip_fuel (g : Text → Nat) (hg : ∀ s, g s ≤ s.length) : ∀ (n : Nat) (s : Text), s.length ≤ n → strip g n s = strip g s.length s
  | 0, s, h => by rw [show s.length = 0 by omega]
  | n+1, s, h => by
    cases s with
    | nil =>
      have := hg []
      rw [strip, if_pos (by simpa using this)]; rfl
    | cons a t =>
      rw [List.length_cons, strip, strip]
      split
      · rfl
      · have := hg (a :: t)
        rw [List.length_cons] at this h
        have l : ((a :: t).drop (g (a :: t))).length ≤ t.length := by rw [List.length_drop, List.length_cons]; omega
        rw [strip_fuel g hg n _ (by omega), strip_fuel g hg t.length _ l]
theorem drops_zero (g : Text → Nat) (s : Text) (h : g s = 0) : drops g s = s := by
  unfold drops; cases s with
  | nil => rfl
  | cons a t => rw [List.length_cons, strip, if_pos h]
theorem drops_step (g : Text → Nat) (hg : ∀ s, g s ≤ s.length) (s : Text) (h : g s ≠ 0) : drops g s = drops g (s.drop (g s)) := by
  cases s with
  | nil => have := hg []; simp at this; exact absurd this h
  | cons a t =>
    unfold drops
    rw [List.length_cons, strip, if_neg h, strip_fuel g hg]
    rw [List.length_drop, List.length_cons]; omega

theorem strip_le (g : Text → Nat) : ∀ (n : Nat) (s : Text), (strip g n s).length ≤ s.length
  | 0, s => Nat.le_refl _
  | n+1, s => by
    rw [strip]; split
    · exact Nat.le_refl _
    · exact Nat.le_trans (strip_le g n _) (by rw [List.length_drop]; omega)
theorem lead_le (s : Text) : (lead s).length ≤ s.length := strip_le ..
theorem tail_le (s : Text) : (tail s).length ≤ s.length := by
  have := strip_le back s.length s.reverse
  rw [List.length_reverse] at this
  rw [tail, drops, List.length_reverse, List.length_reverse]; exact this
theorem trim_le (s : Text) : (trim s).length ≤ s.length := Nat.le_trans (tail_le _) (lead_le _)

/-! ### The loops -/

/-- Go's int has w bits, and n fits in one. -/
def Fits (w n : Nat) : Prop := (w = 64 ∧ n ≤ 9223372036854775807) ∨ (w = 32 ∧ n ≤ 2147483647)
instance (w n : Nat) : Decidable (Fits w n) := inferInstanceAs (Decidable (_ ∨ _))
theorem Fits.le {w n m : Nat} (h : Fits w n) (k : m ≤ n) : Fits w m := by unfold Fits at *; omega
theorem Fits.width {w n : Nat} (h : Fits w n) : w = 64 ∨ w = 32 := by unfold Fits at *; omega
theorem Fits.int {w n : Nat} (h : Fits w n) (x : Int) (lo : -9 ≤ x) (hi : x ≤ n) : (BitVec.ofInt w x).toInt = x := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [BitVec.toInt_ofInt, Int.bmod] <;> omega

/-- `run` repeats `step` until it is done. -/
structure Loop {A B S : Type} (step next : A → S) (done : B → S) (run : Nat → A → S) : Prop where
  go : ∀ f a b, step a = next b → run (f+1) a = run f b
  stop : ∀ f a r, step a = done r → run (f+1) a = done r

/-- From `a` the loop returns `x` within `n` passes. -/
def Lands {A S : Type} (run : Nat → A → S) (a : A) (n : Nat) (x : S) : Prop := ∀ f, n ≤ f → run f a = x

section
variable {A B S : Type} {step next : A → S} {done : B → S} {run : Nat → A → S}
theorem Loop.more (L : Loop step next done run) {a b : A} {n : Nat} {x : S} (h : step a = next b) (k : Lands run b n x) : Lands run a (n+1) x := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [L.go g a b h, k g (by omega)]
theorem Loop.last (L : Loop step next done run) {a : A} {r : B} (h : step a = done r) : Lands run a 1 (done r) := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  exact L.stop g a r h
theorem Lands.le {a : A} {n m : Nat} {x : S} (h : Lands run a n x) (k : n ≤ m) : Lands run a m x := fun f hf => h f (by omega)
end

section
variable {S : Type} {w : Nat} {s : Text}

/-- One row of the table: from lo to hi in steps of st. -/
def row (done : Bool → S) (panic : S) (r lo hi st : BitVec 16) (more : S) : S :=
  if r < lo then done false else if r ≤ hi then (if st = 1 then done true else if st ≠ 0 then done (decide ((r - lo) % st = 0)) else panic) else more

theorem row_eq (done : Bool → S) (panic : S) (r lo hi st : BitVec 16) (more : S) : row done panic r lo hi st more =
    if r.toNat < lo.toNat then done false else if r.toNat ≤ hi.toNat then (if st = 1 then done true else if st ≠ 0 then done (decide ((r - lo) % st = 0)) else panic) else more := by
  simp only [row, BitVec.lt_def, BitVec.le_def]

theorem table_pass (hw : Fits w 4) (next : Int → S) (done : Bool → S) (panic : S) (r : BitVec 16) (hr : 256 ≤ r.toNat) :
    let v := r.toNat
    tableStep w next done panic r (-1) = (if v ≤ 5760 then done (space v) else next 0) ∧
    (5760 < v → tableStep w next done panic r 0 = if v ≤ 8202 then done (space v) else next 1) ∧
    (8202 < v → tableStep w next done panic r 1 = if v < 8232 then done (space v) else if v ≤ 8233 then done (space v) else next 2) ∧
    (8233 < v → tableStep w next done panic r 2 = if v ≤ 8287 then done (space v) else next 3) ∧
    (8287 < v → tableStep w next done panic r 3 = if v ≤ 12288 then done (space v) else next 4) ∧
    (12288 < v → tableStep w next done panic r 4 = done (space v)) := by
  have e0 := hw.int 0 (by omega) (by omega)
  have e1 := hw.int 1 (by omega) (by omega)
  have e2 := hw.int 2 (by omega) (by omega)
  have e3 := hw.int 3 (by omega) (by omega)
  have e4 := hw.int 4 (by omega) (by omega)
  have e5 : ¬ (BitVec.ofInt w (1 + 4)).toInt < 5 := by rcases hw.width with rfl | rfl <;> decide
  have lt := r.isLt
  have no : ∀ v, 256 ≤ v → ¬ (v = 5760 ∨ 8192 ≤ v ∧ v ≤ 8202 ∨ v = 8232 ∨ v = 8233 ∨ v = 8239 ∨ v = 8287 ∨ v = 12288) → space v = false := by
    intro v h1 h2; simp only [space, decide_eq_false_iff_not]; omega
  have yes : ∀ v, (v = 5760 ∨ 8192 ≤ v ∧ v ≤ 8202 ∨ v = 8232 ∨ v = 8233 ∨ v = 8239 ∨ v = 8287 ∨ v = 12288) → space v = true := by
    intro v h; simp only [space, decide_eq_true_eq]; omega
  intro v
  have hv : v = r.toNat := rfl
  clear_value v
  refine ⟨?_, fun big => ?_, fun big => ?_, fun big => ?_, fun big => ?_, fun big => ?_⟩
  · simp only [tableStep, show (1 + -1 : Int) = 0 from rfl, e0]
    show row done panic r 160 5760 5600 (next 0) = _
    rw [row_eq, ← hv]
    show (if v < 160 then _ else if v ≤ 5760 then _ else _) = _
    rw [if_neg (by omega)]
    by_cases q : v ≤ 5760
    · rw [if_pos q, if_pos q, if_neg (by decide), if_pos (by decide)]
      congr 1
      have m : ((r - 160) % 5600 : BitVec 16).toNat = (v - 160) % 5600 := by
        rw [BitVec.toNat_umod, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; show 160 ≤ _; omega), ← hv]; rfl
      by_cases k : v = 5760
      · rw [yes v (by omega), decide_eq_true_eq, ← BitVec.toNat_inj, m, k]; rfl
      · rw [no v (by omega) (by omega), decide_eq_false_iff_not, ← BitVec.toNat_inj, m]; show ¬ _ = 0; omega
    · rw [if_neg q, if_neg q]
  · simp only [tableStep, show (1 + 0 : Int) = 1 from rfl, e1]
    show row done panic r 8192 8202 1 (next 1) = _
    rw [row_eq, ← hv]
    show (if v < 8192 then _ else if v ≤ 8202 then _ else _) = _
    by_cases q : v < 8192
    · rw [if_pos q, if_pos (by omega), no v (by omega) (by omega)]
    rw [if_neg q]; by_cases q : v ≤ 8202
    · rw [if_pos q, if_pos q, if_pos rfl, yes v (by omega)]
    · rw [if_neg q, if_neg q]
  · simp only [tableStep, show (1 + 1 : Int) = 2 from rfl, e2]
    show row done panic r 8232 8233 1 (next 2) = _
    rw [row_eq, ← hv]
    show (if v < 8232 then _ else if v ≤ 8233 then _ else _) = _
    by_cases q : v < 8232
    · rw [if_pos q, if_pos q, no v (by omega) (by omega)]
    rw [if_neg q, if_neg q]; by_cases q : v ≤ 8233
    · rw [if_pos q, if_pos q, if_pos rfl, yes v (by omega)]
    · rw [if_neg q, if_neg q]
  · simp only [tableStep, show (1 + 2 : Int) = 3 from rfl, e3]
    show row done panic r 8239 8287 48 (next 3) = _
    rw [row_eq, ← hv]
    show (if v < 8239 then _ else if v ≤ 8287 then _ else _) = _
    by_cases q : v < 8239
    · rw [if_pos q, if_pos (by omega), no v (by omega) (by omega)]
    rw [if_neg q]; by_cases q : v ≤ 8287
    · rw [if_pos q, if_pos q, if_neg (by decide), if_pos (by decide)]
      congr 1
      have m : ((r - 8239) % 48 : BitVec 16).toNat = (v - 8239) % 48 := by
        rw [BitVec.toNat_umod, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; show 8239 ≤ _; omega), ← hv]; rfl
      by_cases k : v = 8287 ∨ v = 8239
      · rw [yes v (by omega), decide_eq_true_eq, ← BitVec.toNat_inj, m]; show _ = 0; omega
      · rw [no v (by omega) (by omega), decide_eq_false_iff_not, ← BitVec.toNat_inj, m]; show ¬ _ = 0; omega
    · rw [if_neg q, if_neg q]
  · simp only [tableStep, show (1 + 3 : Int) = 4 from rfl, e4]
    show row done panic r 12288 12288 1 (next 4) = _
    rw [row_eq, ← hv]
    show (if v < 12288 then _ else if v ≤ 12288 then _ else _) = _
    by_cases q : v < 12288
    · rw [if_pos q, if_pos (by omega), no v (by omega) (by omega)]
    rw [if_neg q]; by_cases q : v ≤ 12288
    · rw [if_pos q, if_pos q, if_pos rfl, yes v (by omega)]
    · rw [if_neg q, if_neg q]
  · unfold tableStep; rw [if_neg e5, no v (by omega) (by omega)]

theorem table_run (hw : Fits w 4) (next : Int → S) (done : Bool → S) (panic : S) (r : BitVec 16) (hr : 256 ≤ r.toNat)
    {run : Nat → Int → S} (L : Loop (tableStep w next done panic r) next done run) : Lands run (-1) 6 (done (space r.toNat)) := by
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := table_pass hw next done panic r hr
  by_cases q0 : r.toNat ≤ 5760
  · exact (L.last (by rw [p0, if_pos q0])).le (by omega)
  refine L.more (by rw [p0, if_neg q0]) ?_
  have p1 := p1 (by omega)
  by_cases q1 : r.toNat ≤ 8202
  · exact (L.last (by rw [p1, if_pos q1])).le (by omega)
  refine L.more (by rw [p1, if_neg q1]) ?_
  have p2 := p2 (by omega)
  by_cases q2 : r.toNat ≤ 8233
  · exact (L.last (by rw [p2, if_pos q2, ite_self])).le (by omega)
  refine L.more (by rw [p2, if_neg q2, if_neg (by omega)]) ?_
  have p3 := p3 (by omega)
  by_cases q3 : r.toNat ≤ 8287
  · exact (L.last (by rw [p3, if_pos q3])).le (by omega)
  refine L.more (by rw [p3, if_neg q3]) ?_
  have p4 := p4 (by omega)
  by_cases q4 : r.toNat ≤ 12288
  · exact (L.last (by rw [p4, if_pos q4])).le (by omega)
  refine L.more (by rw [p4, if_neg q4]) ?_
  exact L.last (p5 (by omega))

theorem word32 (v n : Nat) (h : v ≤ 1114111) (hn : n < 4294967296) : (BitVec.ofInt 32 (v : Int) ≤ BitVec.ofNat 32 n) ↔ v ≤ n := by
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega

theorem wide_eq (done : Bool → S) (call : BitVec 16 → (Bool → S) → S) (v : Nat) (h : v ≤ 1114111) (big : 256 ≤ v)
    (c : ∀ b : BitVec 16, 256 ≤ b.toNat → ∀ k, call b k = k (space b.toNat)) : wide done call (v : Int) = done (space v) := by
  unfold wide
  have e : ((BitVec.ofInt 32 (v : Int)) ≤ (BitVec.ofNat 32 ((12288 : BitVec 16) : BitVec 16).toNat)) ↔ v ≤ 12288 := word32 v 12288 h (by omega)
  by_cases q : v ≤ 12288
  · have t : (BitVec.ofInt 16 (v : Int)).toNat = v := by rw [BitVec.toNat_ofInt]; omega
    rw [if_pos (e.2 q), c _ (by omega), t]
  · rw [if_neg (fun x => q (e.1 x))]
    congr 1; symm; simp only [space, decide_eq_false_iff_not]; omega

theorem goSpace_eq (done : Bool → S) (call : Int → (Bool → S) → S) (v : Nat) (h : v ≤ 1114111)
    (c : 256 ≤ v → ∀ k, call v k = k (space v)) : goSpace done call (v : Int) = done (space v) := by
  unfold goSpace
  have e : ((BitVec.ofInt 32 (v : Int)) ≤ 255) ↔ v ≤ 255 := word32 v 255 h (by omega)
  by_cases q : v ≤ 255
  · rw [if_pos (e.2 q)]
    have at' : ∀ n : Nat, (v : Int) = n ↔ v = n := fun n => Int.ofNat_inj
    have key : ∀ (b : Bool), space v = b → done b = done (space v) := fun b h => by rw [h]
    by_cases s : space v = true
    · simp only [s]; simp only [space, decide_eq_true_eq] at s
      repeat (refine of_ite (· = done true) (fun _ => rfl) (fun _ => ?_))
      omega
    · have s' : space v = false := by simpa using s
      rw [s']; simp only [space, decide_eq_false_iff_not] at s'
      repeat rw [if_neg (by omega)]
  · rw [if_neg (fun x => q (e.1 x)), c (by omega)]

theorem goRune_eq (done : Int × Int → S) (panic : S) (call : Text → (Int × Int → S) → S) (s : Text)
    (c : ∀ k, call s k = k (((decode s).1 : Int), ((decode s).2 : Int))) : goRune done panic call s = done (((decode s).1 : Int), ((decode s).2 : Int)) := by
  unfold goRune
  cases s with
  | nil => rw [if_neg (by simp), c]
  | cons a t =>
    have p : (0 : Nat) ≤ 0 ∧ (0 : Int) < ((a :: t).length : Int) := ⟨Nat.le_refl _, by simp only [List.length_cons]; omega⟩
    rw [if_pos (by simp), if_pos p]
    by_cases q : a.toNat < 128
    · rw [if_pos (show ((a :: t)[(Int.toNat 0)]?).getD 0 < 128 from q), if_pos p, decode_ascii a t q]
      rw [show ((a :: t)[(Int.toNat 0)]?).getD 0 = a from rfl, word]; rfl
    · rw [if_neg (show ¬ ((a :: t)[(Int.toNat 0)]?).getD 0 < 128 from q), c]

/-- What one step back in a string finds: a character r of k bytes. -/
def Last (s : Text) (r k : Nat) : Prop :=
  1 ≤ k ∧ k ≤ s.length ∧ r ≤ 1114111 ∧ space r = decide (back s.reverse ≠ 0) ∧ (back s.reverse ≠ 0 → k = back s.reverse) ∧
  ∀ q : Text, nth q 0 < 128 ∨ 192 ≤ nth q 0 → (decode (s.drop (s.length - k) ++ q)).2 = k

theorem back_drop (s : Text) (k : Nat) : (s.reverse).drop k = (s.take (s.length - k)).reverse := by rw [List.drop_reverse]

theorem lead_run (next done : Int → S) (call : Int → (Bool → S) → S)
    (c : ∀ v : Nat, v ≤ 1114111 → ∀ k, call v k = k (space v)) {run : Nat → Int → S}
    (L : Loop (indexStep next done call s false) next done run) : ∀ (n i : Nat), s.length - i ≤ n → i ≤ s.length →
    ∃ j : Int, Lands run i (n + 1) (done j) ∧ ((j = -1 ∧ drops gap (s.drop i) = []) ∨ (0 ≤ j ∧ j ≤ s.length ∧ drops gap (s.drop i) = s.drop j.toNat)) := by
  intro n
  induction n with
  | zero =>
    intro i h1 h2
    have : i = s.length := by omega
    subst this
    refine ⟨-1, L.last (by unfold indexStep; rw [if_neg (by omega)]), Or.inl ⟨rfl, ?_⟩⟩
    rw [List.drop_length]; exact drops_zero _ _ (by decide)
  | succ n ih =>
    intro i h1 h2
    by_cases q : i = s.length
    · subst q
      refine ⟨-1, (L.last (by unfold indexStep; rw [if_neg (by omega)])).le (by omega), Or.inl ⟨rfl, ?_⟩⟩
      rw [List.drop_length]; exact drops_zero _ _ (by decide)
    have l : 0 < (s.drop i).length := by rw [List.length_drop]; omega
    have z := decode_size _ l
    have g := decode_gap _ l
    have p : indexStep next done call s false i = if space (decode (s.drop i)).1 = false then done i else next (((i + (decode (s.drop i)).2 : Nat)) : Int) := by
      unfold indexStep
      rw [if_pos (by omega), show runeAt s i = ((decode (s.drop i)).1 : Int) from by unfold runeAt; rw [if_neg (by omega), Int.toNat_natCast], c _ z.2.2.2,
        show nextOffset s i = ((i + (decode (s.drop i)).2 : Nat) : Int) from by unfold nextOffset; rw [if_neg (by omega), Int.toNat_natCast]; omega]
    rw [List.length_drop] at z
    by_cases e : gap (s.drop i) = 0
    · refine ⟨i, (L.last (by rw [p, if_pos (by rw [g.1, e]; rfl)])).le (by omega), Or.inr ⟨by omega, by omega, ?_⟩⟩
      rw [drops_zero _ _ e, Int.toNat_natCast]
    · obtain ⟨j, h, k⟩ := ih (i + (decode (s.drop i)).2) (by omega) (by omega)
      refine ⟨j, L.more (by rw [p, if_neg (by rw [g.1]; simp [e])]) h, ?_⟩
      rw [drops_step gap gap_le _ e, List.drop_drop, ← g.2 e]; exact k

theorem leftCut_eq (done : Text → S) (panic : S) (call : Text → (Int → S) → S) (s : Text)
    (c : ∃ j : Int, (∀ k, call s k = k j) ∧ ((j = -1 ∧ lead s = []) ∨ (0 ≤ j ∧ j ≤ s.length ∧ lead s = s.drop j.toNat))) :
    leftCut done panic call s = done (lead s) := by
  obtain ⟨j, c, h⟩ := c
  unfold leftCut; rw [c]
  rcases h with ⟨h, e⟩ | ⟨h1, h2, e⟩
  · rw [if_pos h, e]
  · rw [if_neg (by omega), if_pos ⟨h1, h2, Int.le_refl _⟩, e, Int.toNat_natCast, List.take_length]

theorem reverse_nth (s : Text) (i : Nat) (h : i < s.length) : nth s.reverse i = nth s (s.length - 1 - i) := nth_reverse s i h

/-- The bytes of a white space character at the end. -/
theorem back_first (s : Text) (h : back s ≠ 0) : nth s (back s - 1) < 128 ∨ 192 ≤ nth s (back s - 1) := by
  rcases back_cases s with ⟨e, k⟩ | ⟨e, k⟩ | ⟨e, k⟩ | ⟨e, _⟩
  · rw [e]; simp only [one, decide_eq_true_eq] at k; show nth s 0 < 128 ∨ 192 ≤ nth s 0; omega
  · rw [e]; simp only [duo, decide_eq_true_eq] at k; show nth s 1 < 128 ∨ 192 ≤ nth s 1; omega
  · rw [e]; simp only [trio, decide_eq_true_eq] at k; show nth s 2 < 128 ∨ 192 ≤ nth s 2; omega
  · exact absurd e h

theorem right_run (hf : Fits w s.length) (next done : Int → S) (panic : S) (call : Text → (Int × Int → S) → S) (call₂ : Int → (Bool → S) → S)
    (c : ∀ t : Text, 0 < t.length → t.length ≤ s.length → ∃ r k : Nat, (∀ κ, call t κ = κ ((r : Int), (k : Int))) ∧ Last t r k)
    (c₂ : ∀ v : Nat, v ≤ 1114111 → ∀ k, call₂ v k = k (space v)) {run : Nat → Int → S}
    (L : Loop (lastIndexStep w next done panic call call₂ s false) next done run) : ∀ (n i : Nat), i ≤ n → i ≤ s.length → (nth s i < 128 ∨ 192 ≤ nth s i) →
    ∃ j : Int, Lands run i (n + 1) (done j) ∧ ((j = -1 ∧ drops back (s.take i).reverse = []) ∨
      ∃ e : Nat, e ≤ s.length ∧ 0 ≤ j ∧ j ≤ e ∧ drops back (s.take i).reverse = (s.take e).reverse ∧ j + (decode (s.drop j.toNat)).2 = e) := by
  intro n
  induction n with
  | zero =>
    intro i h1 h2 _
    have : i = 0 := by omega
    subst this
    exact ⟨-1, L.last (by unfold lastIndexStep; rw [if_neg (by omega)]), Or.inl ⟨rfl, drops_zero _ _ rfl⟩⟩
  | succ n ih =>
    intro i h1 h2 stop
    by_cases q : i = 0
    · subst q
      exact ⟨-1, (L.last (by unfold lastIndexStep; rw [if_neg (by omega)])).le (by omega), Or.inl ⟨rfl, drops_zero _ _ rfl⟩⟩
    have len : (s.take i).length = i := by rw [List.length_take]; omega
    obtain ⟨r, k, hc, l1, l2, l3, l4, l5, l6⟩ := c (s.take i) (by omega) (by omega)
    rw [len] at l2 l6
    have p : lastIndexStep w next done panic call call₂ s false i = if space r = false then done ((i - k : Nat) : Int) else next ((i - k : Nat) : Int) := by
      unfold lastIndexStep
      rw [if_pos (by omega), if_pos (by omega), Int.toNat_natCast, show Int.toNat 0 = 0 from rfl, List.drop_zero, hc, c₂ _ l3,
        hf.int _ (by omega) (by omega), show (i : Int) - (k : Int) = ((i - k : Nat) : Int) by omega]
    by_cases e : back (s.take i).reverse = 0
    · refine ⟨((i - k : Nat) : Int), (L.last (by rw [p, if_pos (by rw [l4, e]; rfl)])).le (by omega), Or.inr ⟨i, h2, by omega, by omega, drops_zero _ _ e, ?_⟩⟩
      have := l6 (s.drop i) (by rw [nth_drop]; exact stop)
      rw [← List.drop_append_of_le_length (by omega), List.take_append_drop] at this
      rw [Int.toNat_natCast, this]; omega
    · have bl := back_first _ e
      have ble := back_le (s.take i).reverse
      rw [List.length_reverse, len] at ble
      have ek := l5 e
      rw [nth_reverse _ _ (by omega), nth_take _ _ _ (by omega), len, ← ek, show i - 1 - (k - 1) = i - k by omega] at bl
      obtain ⟨j, h, m⟩ := ih (i - k) (by omega) (by omega) bl
      refine ⟨j, L.more (by rw [p, if_neg (by rw [l4]; simp [e])]) h, ?_⟩
      rw [drops_step back back_le _ e, List.drop_reverse, len, ← ek, List.take_take, Nat.min_eq_left (by omega)]
      exact m

theorem rightCut_eq (hf : Fits w s.length) (done : Text → S) (panic : S) (call : Text → (Int → S) → S) (call₂ : Text → (Int × Int → S) → S)
    (c : ∃ j : Int, (∀ k, call s k = k j) ∧ ((j = -1 ∧ drops back s.reverse = []) ∨
      ∃ e : Nat, e ≤ s.length ∧ 0 ≤ j ∧ j ≤ e ∧ drops back s.reverse = (s.take e).reverse ∧ j + (decode (s.drop j.toNat)).2 = e))
    (c₂ : ∀ t k, call₂ t k = k (((decode t).1 : Int), ((decode t).2 : Int))) :
    rightCut w done panic call call₂ s = done (tail s) := by
  obtain ⟨j, c, h⟩ := c
  unfold rightCut tail; rw [c]
  rcases h with ⟨h, e⟩ | ⟨e, h1, h2, h3, h4, h5⟩
  · subst h
    rw [if_neg (by omega), show (1 + -1 : Int) = 0 from rfl, hf.int 0 (by omega) (by omega), if_pos (by omega), e]; rfl
  · rw [if_pos h2, if_pos (by omega), c₂, Int.toNat_natCast, List.take_length]
    simp only []
    rw [h5, hf.int e (by omega) (by omega), if_pos (by omega), h4, List.reverse_reverse]; rfl

theorem cutBoth_eq (done : Text → S) (call call₂ : Text → (Text → S) → S) (c : ∀ k, call s k = k (lead s)) (c₂ : ∀ k, call₂ (lead s) k = k (tail (lead s))) :
    cutBoth done call call₂ s = done (trim s) := by
  unfold cutBoth trim; rw [c, c₂]

end

/-! ### The end of a string -/

section
variable {S : Type} {w : Nat}

def cont (x : Nat) : Prop := 128 ≤ x ∧ x < 192
instance (x : Nat) : Decidable (cont x) := inferInstanceAs (Decidable (_ ∧ _))
set_option maxRecDepth 100000 in
theorem starts (x : BitVec 8) : (decide ((x &&& 192) ≠ 128)) = decide (¬ cont x.toNat) := by
  have : ∀ y : Fin 256, (decide ((BitVec.ofFin (w := 8) y &&& 192) ≠ 128)) = decide (¬ (128 ≤ y.val ∧ y.val < 192)) := by decide
  exact this x.toFin

/-- Where utf8.DecodeLastRuneInString starts to decode. -/
structure From (t : Text) (j : Nat) : Prop where
  inside : j < t.length
  high : 128 ≤ nth t (t.length - 1)
  between : ∀ i, j < i → i < t.length - 1 → cont (nth t i)
  first : j = 0 ∨ ¬ cont (nth t j) ∨ j + 5 = t.length
  single : j + 1 = t.length → j = 0

theorem From.found {t : Text} {j : Nat} (h : From t j) :
    (back t.reverse ≠ 0 → gap (t.drop j) = back t.reverse ∧ j + back t.reverse = t.length) ∧
    (gap (t.drop j) ≠ 0 → j + gap (t.drop j) = t.length → back t.reverse = gap (t.drop j)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have r0 : nth t.reverse 0 = nth t (t.length - 1) := by rw [nth_reverse _ _ (by omega)]; rfl
  have r1 : 1 < t.length → nth t.reverse 1 = nth t (t.length - 2) := fun h => by rw [nth_reverse _ _ h]; rfl
  have r2 : 2 < t.length → nth t.reverse 2 = nth t (t.length - 3) := fun h => by rw [nth_reverse _ _ h]; rfl
  have z1 := nth_past t.reverse 1
  have z2 := nth_past t.reverse 2
  rw [List.length_reverse] at z1 z2
  have g := gap_cases (t.drop j)
  simp only [nth_drop, Nat.add_zero] at g
  constructor
  · intro hb
    rcases back_cases t.reverse with ⟨e, k⟩ | ⟨e, k⟩ | ⟨e, k⟩ | ⟨e, _⟩
    · simp only [one, decide_eq_true_eq] at k; omega
    · have k' := k; simp only [duo, decide_eq_true_eq] at k'
      have n2 : 1 < t.length := by omega
      have r1 := r1 n2
      have : j = t.length - 2 := by
        have := h3 (t.length - 2); unfold cont at this; omega
      rw [r0, r1] at k
      have a1 : j + 1 = t.length - 1 := by omega
      rw [this] at a1; rw [this, a1] at g
      rw [e, this]; refine ⟨?_, by omega⟩
      rcases g with ⟨_, g⟩ | ⟨g, _⟩ | ⟨_, g⟩ | ⟨_, _, g, _⟩
      · simp only [one, decide_eq_true_eq] at g; omega
      · exact g
      · simp only [trio, decide_eq_true_eq] at g; omega
      · rw [k] at g; cases g
    · have k' := k; simp only [trio, decide_eq_true_eq] at k'
      have n2 : 2 < t.length := by omega
      have r1 := r1 (by omega)
      have r2 := r2 n2
      have : j = t.length - 3 := by
        have a := h3 (t.length - 3)
        have b : j ≠ t.length - 2 := by
          rintro rfl; unfold cont at h4; omega
        unfold cont at a; omega
      rw [r0, r1, r2] at k
      have a1 : j + 1 = t.length - 2 := by omega
      have a2 : j + 2 = t.length - 1 := by omega
      rw [this] at a1 a2; rw [this, a1, a2] at g
      rw [e, this]; refine ⟨?_, by omega⟩
      rcases g with ⟨_, g⟩ | ⟨_, g⟩ | ⟨g, _⟩ | ⟨_, _, _, g⟩
      · simp only [one, decide_eq_true_eq] at g; omega
      · simp only [duo, decide_eq_true_eq] at g; omega
      · exact g
      · rw [k] at g; cases g
    · exact absurd e hb
  · intro hg hj
    have b := back_cases t.reverse
    rcases g with ⟨e, k⟩ | ⟨e, k⟩ | ⟨e, k⟩ | ⟨e, _⟩
    · have : j = t.length - 1 := by omega
      rw [this] at k; simp only [one, decide_eq_true_eq] at k; omega
    · have a0 : j = t.length - 2 := by omega
      have a1 : j + 1 = t.length - 1 := by omega
      rw [a1, a0, ← r0, ← r1 (by omega)] at k; rw [e]
      rcases b with ⟨_, b⟩ | ⟨b, _⟩ | ⟨_, b⟩ | ⟨_, _, b, _⟩
      · simp only [one, decide_eq_true_eq] at b; omega
      · exact b
      · simp only [duo, trio, decide_eq_true_eq] at b k; omega
      · rw [k] at b; cases b
    · have a0 : j = t.length - 3 := by omega
      have a1 : j + 1 = t.length - 2 := by omega
      have a2 : j + 2 = t.length - 1 := by omega
      rw [a1, a2, a0, ← r0, ← r1 (by omega), ← r2 (by omega)] at k; rw [e]
      rcases b with ⟨_, b⟩ | ⟨_, b⟩ | ⟨b, _⟩ | ⟨_, _, _, b⟩
      · simp only [one, decide_eq_true_eq] at b; omega
      · simp only [duo, trio, decide_eq_true_eq] at b k; omega
      · exact b
      · rw [k] at b; cases b
    · exact absurd e hg

/-- What the function returns once it knows where to start. -/
theorem From.last {t : Text} {j : Nat} (h : From t j) :
    let d := if j + (decode (t.drop j)).2 = t.length then decode (t.drop j) else (65533, 1)
    Last t d.1 d.2 := by
  have b := h.found
  have in' := h.inside
  have l : (t.drop j).length = t.length - j := List.length_drop ..
  have z := decode_size (t.drop j) (by omega)
  have g := decode_gap (t.drop j) (by omega)
  by_cases q : j + (decode (t.drop j)).2 = t.length
  · simp only [if_pos q]
    refine ⟨z.1, by omega, z.2.2.2, ?_, ?_, ?_⟩
    · rw [g.1, decide_eq_decide]
      constructor
      · intro x; rw [b.2 x (by rw [← g.2 x]; exact q)]; exact x
      · intro x; rw [(b.1 x).1]; exact x
    · intro x; have := (b.1 x).2; omega
    · intro s hs
      rw [show t.length - (decode (t.drop j)).2 = j by omega]
      rw [decode_append _ s (by omega) (Or.inl (by omega)) hs]; omega
  · simp only [if_neg q]
    have nb : back t.reverse = 0 := by
      apply Classical.byContradiction; intro x
      have := b.1 x
      exact q (by rw [g.2 (by rw [this.1]; exact x), this.1]; exact this.2)
    refine ⟨by omega, by omega, by omega, by rw [nb]; rfl, fun x => absurd nb x, ?_⟩
    intro s hs
    have l1 : (t.drop (t.length - 1)).length = 1 := by rw [List.length_drop]; omega
    rw [decode_append _ s (by omega) (Or.inr l1) hs, l1]

theorem last_run {t : Text} (hf : Fits w t.length) (next : Int → Int → Int → S) (done : Int → Int → S) (panic : S) (call : Text → (Int × Int → S) → S)
    (c : ∀ u : Text, ∀ κ, call u κ = κ (((decode u).1 : Int), ((decode u).2 : Int)))
    {run : Nat → Int × Int × Int → S}
    (L : Loop (fun p => lastStep w next done panic call t p.1 p.2.1 p.2.2) (fun p => next p.1 p.2.1 p.2.2) (fun p : Int × Int => done p.1 p.2) run)
    (high : 128 ≤ nth t (t.length - 1)) (some : 0 < t.length) :
    ∀ x : Nat, x ≤ t.length - 1 → t.length ≤ x + 4 → (∀ i, x ≤ i → i < t.length - 1 → cont (nth t i)) →
    ∃ r k : Nat, Lands run ((x : Int) - 1, (t.length : Int), max ((t.length : Int) - 4) 0) (x + 1) (done r k) ∧ Last t r k := by
  have finish : ∀ j : Nat, From t j → ∃ r k : Nat, Last t r k ∧
      (call ((t.take (Int.toNat t.length)).drop j) (fun b => if (BitVec.ofInt w (j + b.2)).toInt ≠ t.length then done 65533 1 else done b.1 b.2)) = done r k := by
    intro j h
    have := h.last
    have in' := h.inside
    have z := decode_size (t.drop j) (by rw [List.length_drop]; omega)
    rw [List.length_drop] at z
    refine ⟨_, _, this, ?_⟩
    rw [Int.toNat_natCast, List.take_length, c]
    simp only []
    rw [hf.int _ (by omega) (by omega)]
    by_cases q : j + (decode (t.drop j)).2 = t.length
    · rw [if_neg (by omega)]; simp only [if_pos q]
    · rw [if_pos (by omega)]; simp only [if_neg q]; rfl
  intro x
  induction x with
  | zero =>
    intro h1 h2 h3
    obtain ⟨r, k, l, e⟩ := finish 0 ⟨some, high, fun i _ b => h3 i (by omega) b, Or.inl rfl, fun _ => rfl⟩
    refine ⟨r, k, L.last (r := ((r : Int), (k : Int))) ?_, l⟩
    simp only [lastStep]
    rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
    exact e
  | succ y ih =>
    intro h1 h2 h3
    have e0 : ((y + 1 : Nat) : Int) - 1 = y := by omega
    rw [e0]
    by_cases q : t.length ≤ y + 4
    · by_cases st : cont (nth t y)
      · obtain ⟨r, k, l, e⟩ := ih (by omega) q (fun i a b => by by_cases i = y; subst i; exact st; exact h3 i (by omega) b)
        refine ⟨r, k, L.more ?_ l, e⟩
        simp only [lastStep]
        rw [if_pos (by omega), if_pos (by omega), starts, Int.toNat_natCast, if_neg (by simpa [nth] using st), hf.int _ (by omega) (by omega)]
      · obtain ⟨r, k, l, e⟩ := finish y ⟨by omega, high, fun i a b => h3 i (by omega) b, Or.inr (Or.inl st), fun h => by omega⟩
        refine ⟨r, k, (L.last (r := ((r : Int), (k : Int))) ?_).le (by omega), l⟩
        simp only [lastStep]
        rw [if_pos (by omega), if_pos (by omega), starts, Int.toNat_natCast, if_pos (by simpa [nth] using st), if_neg (by omega), if_pos (by omega)]
        exact e
    · obtain ⟨r, k, l, e⟩ := finish y ⟨by omega, high, fun i a b => h3 i (by omega) b, Or.inr (Or.inr (by omega)), fun h => by omega⟩
      refine ⟨r, k, (L.last (r := ((r : Int), (k : Int))) ?_).le (by omega), l⟩
      simp only [lastStep]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      exact e

/-- Go's table of ASCII white space. -/
def Table (table : List Nat) : Prop := ∀ a : BitVec 8, (BitVec.ofNat 8 ((table[a.toNat]?).getD 0) = 0) ↔ one a.toNat = false

def asciiSpace : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem asciiSpace_eq : Table asciiSpace := by
  intro a
  rw [show asciiSpace = (List.range 256).map (fun a => if one a then 1 else 0) by decide +kernel, tabled]
  cases one a.toNat <;> decide

theorem gap_ascii (s : Text) (h : nth s 0 < 128) : gap s = if one (nth s 0) then 1 else 0 := by
  have g := gap_cases s
  cases o : one (nth s 0)
  · rw [o] at g; simp only [duo, trio, decide_eq_true_eq, Bool.false_eq_true, and_false, false_or] at g ⊢; rw [if_neg (by decide)]; omega
  · rw [gap, o]; rfl
theorem back_ascii (s : Text) (h : nth s 0 < 128) : back s = if one (nth s 0) then 1 else 0 := by
  have g := back_cases s
  cases o : one (nth s 0)
  · rw [o] at g; simp only [duo, trio, decide_eq_true_eq, Bool.false_eq_true, and_false, false_or] at g ⊢; rw [if_neg (by decide)]; omega
  · rw [back, o]; rfl

theorem space_ascii (a : Nat) (h : a < 128) : space a = one a := by
  simp only [space, one, decide_eq_decide]; omega

/-- The whole of utf8.DecodeLastRuneInString. -/
theorem last_eq {t : Text} (hf : Fits w t.length) (next : Int → Int → Int → S) (done : Int → Int → S) (panic : S) (call : Text → (Int × Int → S) → S)
    (c : ∀ u : Text, ∀ κ, call u κ = κ (((decode u).1 : Int), ((decode u).2 : Int)))
    {run : Nat → Int × Int × Int → S}
    (L : Loop (fun p => lastStep w next done panic call t p.1 p.2.1 p.2.2) (fun p => next p.1 p.2.1 p.2.2) (fun p : Int × Int => done p.1 p.2) run)
    (some : 0 < t.length) (f : Nat) (enough : t.length ≤ f) (impl : S)
    (e₁ : ∀ a b c, lastEntry w next done panic t = next a b c → impl = run f (a, b, c)) (e₂ : ∀ r k, lastEntry w next done panic t = done r k → impl = done r k) :
    ∃ r k : Nat, impl = done r k ∧ Last t r k := by
  have h1 := hf.int ((t.length : Int) - 1) (by omega) (by omega)
  have h2 := hf.int ((t.length : Int) - 1 - 1) (by omega) (by omega)
  have h4 := hf.int ((t.length : Int) - 4) (by omega) (by omega)
  have n1 : Int.toNat ((t.length : Int) - 1) = t.length - 1 := by omega
  simp only [lastEntry, h1, h2, h4, n1, word] at e₁ e₂
  rw [if_neg (by omega), if_pos (by omega)] at e₁ e₂
  by_cases q : nth t (t.length - 1) < 128
  · have q' : (((t[t.length - 1]?).getD 0).toNat : Int) < 128 := by unfold nth at q; omega
    have b0 : back t.reverse = if one (nth t (t.length - 1)) then 1 else 0 := by
      have r0 : nth t.reverse 0 = nth t (t.length - 1) := by rw [nth_reverse _ _ some]; rfl
      rw [back_ascii _ (by omega), r0]
    refine ⟨nth t (t.length - 1), 1, e₂ _ _ (by rw [if_pos q']; rfl), by omega, by omega, by have := nth_lt t (t.length - 1); omega, ?_, ?_, ?_⟩
    · rw [b0, space_ascii _ q]; cases one (nth t (t.length - 1)) <;> rfl
    · rw [b0]; cases one (nth t (t.length - 1)) <;> simp
    · intro s hs
      have l1 : (t.drop (t.length - 1)).length = 1 := by rw [List.length_drop]; omega
      rw [decode_append _ s (by omega) (Or.inr l1) hs, l1]
  · have q' : ¬ (((t[t.length - 1]?).getD 0).toNat : Int) < 128 := by unfold nth at q; omega
    obtain ⟨r, k, l, e⟩ := last_run hf next done panic call c L (by omega) some (t.length - 1) (by omega) (by omega) (fun i a b => by omega)
    refine ⟨r, k, ?_, e⟩
    rw [e₁ _ _ _ (if_neg q'), ← l f (by omega)]
    rw [show ((t.length - 1 : Nat) : Int) - 1 = (t.length : Int) - 1 - 1 by omega]

section
variable {s : Text} (hf : Fits w s.length) (table : List Nat) (ht : Table table)
  (next : Bool → Text → Int → Text → Int → Int → S) (done : Text → S) (panic : S) (call call₂ : Text → (Text → S) → S)
  (c : ∀ t : Text, t.length ≤ s.length → ∀ k, call t k = k (trim t)) (c₂ : ∀ t : Text, t.length ≤ s.length → ∀ k, call₂ t k = k (tail t))
  {run : Nat → Bool × Text × Int × Text × Int × Int → S}
  (L : Loop (fun p => trimStep w table next done panic call call₂ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    (fun p => next p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) done run)
include hf ht c₂ L

theorem end_run (u : Text) (hu : u.length ≤ s.length) (z : Int) (keep : one (nth u 0) = false) :
    ∀ h : Nat, 1 ≤ h → h ≤ u.length → Lands run (true, u, (h : Int) - 1, s, (s.length : Int), z) h (done (drops back (u.take h).reverse).reverse) := by
  intro h
  induction h with
  | zero => intro x; omega
  | succ h ih =>
    intro _ h2
    have len : (u.take (h + 1)).length = h + 1 := by rw [List.length_take]; omega
    have b0 : nth (u.take (h + 1)).reverse 0 = nth u h := by rw [nth_reverse _ _ (by omega), len, nth_take _ _ _ (by omega)]; rfl
    have i1 := hf.int (1 + (h : Int)) (by omega) (by omega)
    have i2 := hf.int ((h : Int) - 1) (by omega) (by omega)
    have a1 : Int.toNat (1 + (h : Int)) = h + 1 := by omega
    have e0 : ((h + 1 : Nat) : Int) - 1 = h := by omega
    rw [e0]
    have p : trimStep w table next done panic call call₂ true u h s s.length z =
        if 128 ≤ nth u h then done (tail (u.take (h + 1))) else if one (nth u h) = false then done (u.take (h + 1)) else next true u ((h : Int) - 1) s s.length z := by
      simp only [trimStep, i1, i2, a1, Int.toNat_natCast, if_true]
      rw [if_pos (by omega), if_pos (by omega)]
      by_cases q : 128 ≤ nth u h
      · rw [if_pos (show (u[h]?).getD 0 ≥ 128 from q), if_pos q, if_pos (by omega), c₂ _ (by rw [show Int.toNat 0 = 0 from rfl, List.drop_zero, len]; omega)]; rfl
      · rw [if_neg (show ¬ (u[h]?).getD 0 ≥ 128 from q), if_neg q]
        by_cases o : one (nth u h) = false
        · rw [if_pos ((ht _).2 o), if_pos o, if_pos (by omega)]; rfl
        · rw [if_neg (fun x => o ((ht _).1 x)), if_neg o]
    by_cases q : 128 ≤ nth u h
    · exact (L.last (r := tail (u.take (h + 1))) (by simp only [p]; rw [if_pos q])).le (by omega)
    by_cases o : one (nth u h) = false
    · have b : back (u.take (h + 1)).reverse = 0 := by rw [back_ascii _ (by rw [b0]; omega), b0, o]; rfl
      rw [drops_zero _ _ b, List.reverse_reverse]
      exact (L.last (by simp only [p]; rw [if_neg q, if_pos o])).le (by omega)
    · have b : back (u.take (h + 1)).reverse = 1 := by rw [back_ascii _ (by rw [b0]; omega), b0, if_pos (by simpa using o)]
      have h0 : h ≠ 0 := by rintro rfl; exact o keep
      rw [drops_step back back_le _ (by omega), b, List.drop_reverse, len, List.take_take, Nat.min_eq_left (by omega)]
      exact L.more (b := (true, u, (h : Int) - 1, s, (s.length : Int), z)) (by simp only [p]; rw [if_neg q, if_neg o]) (ih (by omega) (by omega))

include c
theorem trim_run : ∀ (n i : Nat) (z : Int), s.length - i ≤ n → i ≤ s.length → lead (s.drop i) = lead s →
    Lands run (false, s, (i : Int) - 1, s, (s.length : Int), z) (n + s.length + 1) (done (trim s)) := by
  intro n
  induction n with
  | zero =>
    intro i z h1 h2 h3
    have : i = s.length := by omega
    subst this
    have i1 := hf.int (1 + ((s.length : Int) - 1)) (by omega) (by omega)
    refine (L.last ?_).le (by omega)
    simp only [trimStep, Bool.false_eq_true, if_false, i1]
    rw [if_neg (by omega), trim, ← h3, List.drop_length]; rfl
  | succ n ih =>
    intro i z h1 h2 h3
    by_cases q0 : i = s.length
    · exact (ih i z (by omega) h2 h3).le (by omega)
    have i1 := hf.int (1 + ((i : Int) - 1)) (by omega) (by omega)
    have a1 : (1 + ((i : Int) - 1)) = i := by omega
    rw [a1] at i1
    have len : (s.drop i).length = s.length - i := List.length_drop ..
    have i2 := hf.int (((s.drop i).length : Int) - 1) (by omega) (by omega)
    have n0 : nth (s.drop i) 0 = nth s i := by rw [nth_drop]; rfl
    have p : trimStep w table next done panic call call₂ false s ((i : Int) - 1) s s.length z =
        if 128 ≤ nth s i then done (trim (s.drop i)) else if one (nth s i) = false then next true (s.drop i) (((s.drop i).length : Int) - 1) s s.length i else next false s i s s.length 0 := by
      simp only [trimStep, a1, i1, Int.toNat_natCast, Bool.false_eq_true, if_false, List.take_length, i2]
      rw [if_pos (by omega), if_pos (by omega)]
      by_cases q : 128 ≤ nth s i
      · rw [if_pos (show (s[i]?).getD 0 ≥ 128 from q), if_pos q, if_pos (by omega), c _ (by omega)]
      · rw [if_neg (show ¬ (s[i]?).getD 0 ≥ 128 from q), if_neg q]
        by_cases o : one (nth s i) = false
        · rw [if_neg (fun x => x ((ht _).2 o)), if_pos o, if_pos (by omega)]
        · rw [if_pos (fun x => o ((ht _).1 x)), if_neg o]
    by_cases q : 128 ≤ nth s i
    · rw [show trim s = trim (s.drop i) by rw [trim, trim, h3]]
      exact (L.last (by simp only [p]; rw [if_pos q])).le (by omega)
    by_cases o : one (nth s i) = false
    · have g : gap (s.drop i) = 0 := by rw [gap_ascii _ (by omega), n0, o]; rfl
      have e := end_run hf table ht next done panic call call₂ c₂ L (s.drop i) (by omega) i (by rw [n0]; exact o) (s.drop i).length (by omega) (Nat.le_refl _)
      rw [List.take_length] at e
      rw [show trim s = (drops back (s.drop i).reverse).reverse by rw [trim, ← h3, lead, drops_zero _ _ g]; rfl]
      exact (L.more (b := (true, s.drop i, ((s.drop i).length : Int) - 1, s, (s.length : Int), (i : Int))) (by simp only [p]; rw [if_neg q, if_pos o]) e).le (by omega)
    · have g : gap (s.drop i) = 1 := by rw [gap_ascii _ (by omega), n0, if_pos (by simpa using o)]
      have e : lead (s.drop (i + 1)) = lead s := by
        rw [← h3, lead, lead, drops_step gap gap_le (s.drop i) (by omega), g, List.drop_drop]
      have := ih (i + 1) 0 (by omega) (by omega) e
      rw [show ((i + 1 : Nat) : Int) - 1 = i by omega] at this
      exact (L.more (b := (false, s, (i : Int), s, (s.length : Int), (0 : Int))) (by simp only [p]; rw [if_neg q, if_neg o]) this).le (by omega)
end
end

/-! ### Finding the functions in a generated model -/

/-- Keep the proof of `goal` as a theorem, because a rule can come to the same
function in several ways. -/
def keep (part : Name) (goal : Term) (t : TacticM Syntax) : TacticM Term := do
  let (type, value) ← proof goal t
  -- Lean allows only names inside that of the theorem that it checks.
  let name := (← Term.getDeclName?).getD .anonymous ++ part
  addDecl (.thmDecl { name, levelParams := [], type, value })
  return mkIdent (`_root_ ++ name)

section
/-- The callee of a function. The numbers are those of its calls in Go's source. -/
def callee (n : Name) (i : Nat) : Name := n.str s!"Callee{i}"
def idents (n : Name) (parts : Array String) : Array Ident := parts.map fun p => mkIdent (`_root_ ++ n ++ p.toName)

macro "one_loop " step:ident run:ident : tactic => `(tactic| exact ⟨
  by intro f a b h; have h' : $step _ = _ := h; rw [$run:ident, h'],
  by intro f a r h; have h' : $step _ = _ := h; rw [$run:ident, h']⟩)

def bind := mkIdent `Vergo.Run.bind
def outcome := mkIdent `Vergo.Outcome.bind

/-- unicode.IsSpace is `space`. -/
def linkSpace (n : Name) (w : Term) : TacticM Term := do
  let (n1, n2) := (callee n 0, callee (callee n 0) 0)
  let #[tI, tRun, tStep, tNext, tDone, tPanic] := idents n2 #["implementation", "run", "step", "Step.next", "Step.done", "Step.panic"] | unreachable!
  let #[wI, wRan, wDone, wPanic, wOut] := idents n1 #["implementation", "ran0", "Step.done", "Step.panic", "Step.exhausted"] | unreachable!
  let #[sI, sRan, sDone, sPanic, sOut] := idents n #["implementation", "ran0", "Step.done", "Step.panic", "Step.exhausted"] | unreachable!
  let table ← keep (n2 ++ `spaces) (← `(∀ (r : BitVec 16) (b : Nat), 256 ≤ r.toNat → 10 ≤ b → $tI r b = $tDone (space r.toNat))) `(tactic| (
    intro r b hr hb
    exact table_run (w := $w) (by decide) $tNext $tDone $tPanic r hr (run := $tRun r) ⟨
      by intro f a b h; have h' : $tStep r a = _ := h; rw [$tRun:ident, h'],
      by intro f a b h; have h' : $tStep r a = _ := h; rw [$tRun:ident, h']⟩ b (by omega)))
  let wide ← keep (n1 ++ `spaces) (← `(∀ v b : Nat, v ≤ 1114111 → 256 ≤ v → 10 ≤ b → $wI (v : Int) b = $wDone (space v))) `(tactic| (
    intro v b h big hb
    exact wide_eq $wDone (fun r k => $bind ($wRan ($tI r b)) k $wPanic $wOut) v h big (fun r hr k => by
      show $bind ($wRan ($tI r b)) k $wPanic $wOut = _; rw [$table:term r b hr hb]; rfl)))
  keep (n ++ `spaces) (← `(∀ v b : Nat, v ≤ 1114111 → 10 ≤ b → $sI (v : Int) b = $sDone (space v))) `(tactic| (
    intro v b h hb
    exact goSpace_eq $sDone (fun r k => $bind ($sRan ($wI r b)) k $sPanic $sOut) v h (fun big k => by
      show $bind ($sRan ($wI v b)) k $sPanic $sOut = _; rw [$wide:term v b h big hb]; rfl)))

/-- utf8.DecodeRuneInString is `decode`. -/
def linkRune (n : Name) (w : Term) : TacticM Term := do
  let #[dI, table, second, third] := idents (callee n 0) #["implementation", "byteTable0", "byteTable1", "byteTable2"] | unreachable!
  let #[rI] := idents n #["implementation"] | unreachable!
  let (done, panic) := (mkIdent `Vergo.Outcome.done, mkIdent `Vergo.Outcome.panic)
  let slow ← keep (callee n 0 ++ `decodes) (← `(∀ s : Text, $dI s = $done (((decode s).1 : Int), ((decode s).2 : Int)))) `(tactic| (
    intro s
    have t : $table = firsts := rfl
    exact go_decode $w (by decide) $table $second $third $done $panic s (by rw [t]; exact firsts_eq) (by decide) (by decide)))
  keep (n ++ `decodes) (← `(∀ s : Text, $rI s = $done (((decode s).1 : Int), ((decode s).2 : Int)))) `(tactic| (
    intro s
    exact goRune_eq $done $panic (fun s k => $outcome ($dI s) k) s (fun k => by
      show $outcome ($dI s) k = _; rw [$slow:term s]; rfl)))

/-- strings.TrimLeftFunc(s, unicode.IsSpace) is `lead`. -/
def linkLeft (n : Name) (w : Term) : TacticM Term := do
  let i := callee n 0
  let space ← linkSpace (callee i 0) w
  let #[cI] := idents (callee i 0) #["implementation"] | unreachable!
  let #[iI, iRun, iStep, iRan, iNext, iDone, iPanic, iOut] := idents i #["implementation", "run", "step", "ran0", "Step.next", "Step.done", "Step.panic", "Step.exhausted"] | unreachable!
  let #[lI, lRan, lDone, lPanic, lOut] := idents n #["implementation", "ran0", "Step.done", "Step.panic", "Step.exhausted"] | unreachable!
  keep (n ++ `trims) (← `(∀ (s : Text) (b : Nat), s.length + 10 ≤ b → $lI s b = $lDone (lead s))) `(tactic| (
    intro s b hb
    refine leftCut_eq $lDone $lPanic (fun s k => $bind ($lRan ($iI s false b)) k $lPanic $lOut) s ?_
    obtain ⟨j, h, r⟩ := lead_run (s := s) $iNext $iDone (fun r k => $bind ($iRan ($cI r b)) k $iPanic $iOut) (fun v hv k => by
        show $bind ($iRan ($cI v b)) k $iPanic $iOut = _; rw [$space:term v b hv (by omega)]; rfl) (run := $iRun s false b) ⟨
      by intro f a b h; have h' : $iStep s false _ a = _ := h; rw [$iRun:ident, h'],
      by intro f a b h; have h' : $iStep s false _ a = _ := h; rw [$iRun:ident, h']⟩ s.length 0 (by omega) (by omega)
    have h : $iI s false b = _ := h b (by omega)
    exact ⟨j, fun k => by show $bind ($lRan ($iI s false b)) k $lPanic $lOut = _; rw [h]; rfl, r⟩))

/-- strings.TrimRightFunc(s, unicode.IsSpace) is `tail`. -/
def linkRight (n : Name) (w : Term) : TacticM Term := do
  let i := callee n 0
  let l := callee i 0
  let lastRune ← linkRune (callee l 1) w
  let rune ← linkRune (callee n 1) w
  let space ← linkSpace (callee i 1) w
  let #[eI] := idents (callee l 1) #["implementation"] | unreachable!
  let #[dI] := idents (callee n 1) #["implementation"] | unreachable!
  let #[cI] := idents (callee i 1) #["implementation"] | unreachable!
  let #[lI, lEntry, lRun, lStep, lNext, lDone, lPanic] := idents l #["implementation", "entry", "run", "step", "Step.next", "Step.done", "Step.panic"] | unreachable!
  let #[iI, iRun, iStep, iRan, iRan1, iNext, iDone, iPanic, iOut] := idents i #["implementation", "run", "step", "ran0", "ran1", "Step.next", "Step.done", "Step.panic", "Step.exhausted"] | unreachable!
  let #[rI, rRan, rDone, rPanic, rOut] := idents n #["implementation", "ran0", "Step.done", "Step.panic", "Step.exhausted"] | unreachable!
  let or := mkIdent `Vergo.Outcome.bindOr
  let last ← keep (l ++ `finds) (← `(∀ (t : Text) (b : Nat), 0 < t.length → Fits $w t.length → t.length + 10 ≤ b → ∃ r k : Nat, $lI t b = $lDone r k ∧ Last t r k)) `(tactic| (
    intro t b some hf hb
    refine last_eq hf $lNext $lDone $lPanic (fun u k => $or ($eI u) k $lPanic) (fun u k => by
        show $or ($eI u) k $lPanic = _; rw [$lastRune:term u]; rfl) (run := fun f p => $lRun t f p.1 p.2.1 p.2.2) ⟨?_, ?_⟩ some b (by omega) _ ?_ ?_
    · rintro f ⟨x, y, z⟩ ⟨x', y', z'⟩ h
      have h' : $lStep t x y z = $lNext x' y' z' := h
      show $lRun t (f + 1) x y z = _; rw [$lRun:ident, h']
    · rintro f ⟨x, y, z⟩ ⟨x', y'⟩ h
      have h' : $lStep t x y z = $lDone x' y' := h
      show $lRun t (f + 1) x y z = _; rw [$lRun:ident, h']
    · intro x y z h; have h' : $lEntry t = $lNext x y z := h; rw [$lI:ident, h']
    · intro x y h; have h' : $lEntry t = $lDone x y := h; rw [$lI:ident, h']))
  keep (n ++ `trims) (← `(∀ (s : Text) (b : Nat), Fits $w s.length → s.length + 10 ≤ b → $rI s b = $rDone (tail s))) `(tactic| (
    intro s b hf hb
    refine rightCut_eq hf $rDone $rPanic (fun s k => $bind ($rRan ($iI s false b)) k $rPanic $rOut) (fun u k => $or ($dI u) k $rPanic) ?_ (fun u k => by
      show $or ($dI u) k $rPanic = _; rw [$rune:term u]; rfl)
    obtain ⟨j, h, r⟩ := right_run hf $iNext $iDone $iPanic (fun u k => $bind ($iRan ($lI u b)) k $iPanic $iOut) (fun r k => $bind ($iRan1 ($cI r b)) k $iPanic $iOut)
      (fun t h1 h2 => by
        obtain ⟨r, k, e, l⟩ := $last t b h1 (hf.le h2) (by omega)
        exact ⟨r, k, fun κ => by show $bind ($iRan ($lI t b)) κ $iPanic $iOut = _; rw [e]; rfl, l⟩)
      (fun v hv k => by show $bind ($iRan1 ($cI v b)) k $iPanic $iOut = _; rw [$space:term v b hv (by omega)]; rfl)
      (run := $iRun s false b) ⟨
      by intro f a b h; have h' : $iStep s false _ a = _ := h; rw [$iRun:ident, h'],
      by intro f a b h; have h' : $iStep s false _ a = _ := h; rw [$iRun:ident, h']⟩ s.length s.length (Nat.le_refl _) (Nat.le_refl _) (by rw [nth_past _ _ (Nat.le_refl _)]; omega)
    have h : $iI s false b = _ := h b (by omega)
    rw [List.take_length] at r
    exact ⟨j, fun k => by show $bind ($rRan ($iI s false b)) k $rPanic $rOut = _; rw [h]; rfl, r⟩))

/-- strings.TrimSpace is `trim`. -/
def linkTrim (n : Name) (w : Term) : TacticM Term := do
  let both := callee n 0
  let left ← linkLeft (callee both 0) w
  let right ← linkRight (callee both 1) w
  let right' ← linkRight (callee n 1) w
  let #[lI] := idents (callee both 0) #["implementation"] | unreachable!
  let #[rI] := idents (callee both 1) #["implementation"] | unreachable!
  let #[eI] := idents (callee n 1) #["implementation"] | unreachable!
  let #[bI, bRan, bRan1, bDone, bPanic, bOut] := idents both #["implementation", "ran0", "ran1", "Step.done", "Step.panic", "Step.exhausted"] | unreachable!
  let #[tRun, tStep, tRan, tRan1, tNext, tDone, tPanic, tOut, table] := idents n #["run", "step", "ran0", "ran1", "Step.next", "Step.done", "Step.panic", "Step.exhausted", "byteTable0"] | unreachable!
  let func ← keep (both ++ `trims) (← `(∀ (s : Text) (b : Nat), Fits $w s.length → s.length + 10 ≤ b → $bI s b = $bDone (trim s))) `(tactic| (
    intro s b hf hb
    have := lead_le s
    exact cutBoth_eq $bDone (fun u k => $bind ($bRan ($lI u b)) k $bPanic $bOut) (fun u k => $bind ($bRan1 ($rI u b)) k $bPanic $bOut)
      (fun k => by show $bind ($bRan ($lI s b)) k $bPanic $bOut = _; rw [$left:term s b hb]; rfl)
      (fun k => by show $bind ($bRan1 ($rI (lead s) b)) k $bPanic $bOut = _; rw [$right:term (lead s) b (hf.le this) (by omega)]; rfl)))
  keep (n ++ `trims) (← `(∀ (s : Text), Fits $w s.length → ∀ f, 2 * s.length + 10 ≤ f → $tRun s f f false s (-1) s (s.length : Int) 0 = $tDone (trim s))) `(tactic| (
    intro s hf b hb
    have t : $table = asciiSpace := rfl
    exact trim_run hf $table (by rw [t]; exact asciiSpace_eq) $tNext $tDone $tPanic (fun u k => $bind ($tRan ($bI u b)) k $tPanic $tOut) (fun u k => $bind ($tRan1 ($eI u b)) k $tPanic $tOut)
      (fun u h k => by show $bind ($tRan ($bI u b)) k $tPanic $tOut = _; rw [$func:term u b (hf.le h) (by omega)]; rfl)
      (fun u h k => by show $bind ($tRan1 ($eI u b)) k $tPanic $tOut = _; rw [$right':term u b (hf.le h) (by omega)]; rfl)
      (run := fun f p => $tRun s b f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) ⟨
        by
          rintro f ⟨x1, x2, x3, x4, x5, x6⟩ ⟨y1, y2, y3, y4, y5, y6⟩ h
          have h' : $tStep s b x1 x2 x3 x4 x5 x6 = $tNext y1 y2 y3 y4 y5 y6 := h
          show $tRun s b (f + 1) x1 x2 x3 x4 x5 x6 = _; rw [$tRun:ident, h'],
        by
          rintro f ⟨x1, x2, x3, x4, x5, x6⟩ r h
          have h' : $tStep s b x1 x2 x3 x4 x5 x6 = $tDone r := h
          show $tRun s b (f + 1) x1 x2 x3 x4 x5 x6 = _; rw [$tRun:ident, h']⟩ s.length 0 0 (by omega) (by omega) rfl b (by omega)))
end

/-! ### Rules about the result -/

theorem strip_end (g : Text → Nat) (hg : ∀ s, g s ≤ s.length) : ∀ (n : Nat) (s : Text), s.length ≤ n → g (strip g n s) = 0
  | 0, s, h => by rw [strip]; have := hg s; omega
  | n+1, s, h => by
    rw [strip]; split
    · assumption
    · have := hg s
      exact strip_end g hg n _ (by rw [List.length_drop]; omega)
theorem strip_drop (g : Text → Nat) : ∀ (n : Nat) (s : Text), ∃ k, strip g n s = s.drop k
  | 0, s => ⟨0, rfl⟩
  | n+1, s => by
    rw [strip]; split
    · exact ⟨0, rfl⟩
    · obtain ⟨k, h⟩ := strip_drop g n (s.drop (g s))
      exact ⟨g s + k, by rw [h, List.drop_drop]⟩

theorem lead_drop (s : Text) : ∃ k, lead s = s.drop k := strip_drop ..
theorem tail_take (s : Text) : ∃ k, tail s = s.take k := by
  obtain ⟨k, h⟩ := strip_drop back s.length s.reverse
  exact ⟨s.length - k, by rw [tail, drops, List.length_reverse, h, List.drop_reverse, List.reverse_reverse]⟩

theorem gap_take (s : Text) (k : Nat) (h : gap s = 0) : gap (s.take k) = 0 := by
  have at_ : ∀ i, nth (s.take k) i = nth s i ∨ nth (s.take k) i = 0 := by
    intro i
    by_cases q : i < k
    · exact Or.inl (nth_take _ _ _ q)
    · exact Or.inr (nth_past _ _ (by rw [List.length_take]; omega))
  have a := at_ 0; have b := at_ 1; have c := at_ 2
  have g := gap_cases s
  rcases gap_cases (s.take k) with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨e, _⟩
  · rw [Or.resolve_right a (by intro x; rw [x] at e; cases e)] at e; rw [gap, e] at h; cases h
  · have e' := e; simp only [duo, decide_eq_true_eq] at e'
    rw [Or.resolve_right a (by omega), Or.resolve_right b (by omega)] at e
    rcases g with ⟨g, _⟩ | ⟨g, _⟩ | ⟨g, _⟩ | ⟨_, _, g, _⟩ <;> first | omega | (rw [e] at g; cases g)
  · have e' := e; simp only [trio, decide_eq_true_eq] at e'
    rw [Or.resolve_right a (by omega), Or.resolve_right b (by omega), Or.resolve_right c (by omega)] at e
    rcases g with ⟨g, _⟩ | ⟨g, _⟩ | ⟨g, _⟩ | ⟨_, _, _, g⟩ <;> first | omega | (rw [e] at g; cases g)
  · exact e

theorem trim_gap (s : Text) : gap (trim s) = 0 := by
  obtain ⟨k, h⟩ := tail_take (lead s)
  rw [trim, h]; exact gap_take _ _ (strip_end gap gap_le _ _ (Nat.le_refl _))
theorem trim_back (s : Text) : back (trim s).reverse = 0 := by
  rw [trim, tail, List.reverse_reverse]; exact strip_end back back_le _ _ (Nat.le_refl _)
theorem trim_same (s : Text) (h : gap s = 0) (k : back s.reverse = 0) : trim s = s := by
  rw [trim, lead, drops_zero _ _ h, tail, drops_zero _ _ k, List.reverse_reverse]
theorem trim_twice (s : Text) : trim (trim s) = trim s := trim_same _ (trim_gap s) (trim_back s)

/-- The result is a part of the string. -/
theorem trim_part (s : Text) : ∃ a b, s = a ++ trim s ++ b := by
  obtain ⟨i, h⟩ := lead_drop s
  obtain ⟨k, e⟩ := tail_take (lead s)
  refine ⟨s.take i, (s.drop i).drop k, ?_⟩
  rw [trim, e, h, List.append_assoc, List.take_append_drop, List.take_append_drop]

/-- What a rule can say about the ends of the result. -/
def filled (t : Text) : Prop := t = [] ∨
  (0 < t.length ∧ one ((t[0]?).getD 0).toNat = false ∧ one ((t[t.length - 1]?).getD 0).toNat = false)
theorem trim_filled (s : Text) : filled (trim s) := by
  by_cases e : trim s = []
  · exact .inl e
  have l : 0 < (trim s).length := List.length_pos_iff.2 e
  refine .inr ⟨l, ?_, ?_⟩
  · have g := trim_gap s
    show one (nth (trim s) 0) = false
    cases o : one (nth (trim s) 0)
    · rfl
    · rw [gap, if_pos o] at g; cases g
  · have g := trim_back s
    show one (nth (trim s) ((trim s).length - 1)) = false
    have r := nth_reverse (trim s) 0 l
    rw [Nat.sub_zero] at r; rw [← r]
    cases o : one (nth (trim s).reverse 0)
    · rfl
    · rw [back, if_pos o] at g; cases g

theorem trim_nil : trim [] = [] := rfl
theorem trim_space (c : BitVec 8) (s : Text) (h : one c.toNat = true) : trim (c :: s) = trim s := by
  have g : gap (c :: s) = 1 := by rw [gap, if_pos (show one (nth (c :: s) 0) = true from h)]
  rw [trim, trim, lead, lead, drops_step gap gap_le _ (by omega), g]; rfl

theorem gap_append (s t : Text) (h : gap s ≠ 0) : gap (s ++ t) = gap s := by
  have l := gap_le s
  have at_ : ∀ i, i < s.length → nth (s ++ t) i = nth s i := fun i k => by rw [nth_append, if_pos k]
  rcases gap_cases s with ⟨e, k⟩ | ⟨e, k⟩ | ⟨e, k⟩ | ⟨e, _⟩
  · rw [e, gap, at_ 0 (by omega), if_pos k]
  · have n : one (nth s 0) = false := by simp only [duo, decide_eq_true_eq] at k; rw [k.1]; rfl
    rw [e, gap, at_ 0 (by omega), at_ 1 (by omega), if_neg (by rw [n]; decide), if_pos k]
  · have n : one (nth s 0) = false ∧ duo (nth s 0) (nth s 1) = false := by
      simp only [one, duo, trio, decide_eq_true_eq, decide_eq_false_iff_not] at k ⊢; omega
    rw [e, gap, at_ 0 (by omega), at_ 1 (by omega), at_ 2 (by omega), if_neg (by rw [n.1]; decide), if_neg (by rw [n.2]; decide), if_pos k]
  · exact absurd e h
theorem lead_append (c : BitVec 8) (hc : one c.toNat = true) : ∀ (n : Nat) (s : Text), s.length ≤ n →
    lead (s ++ [c]) = if lead s = [] then [] else lead s ++ [c] := by
  have l : c.toNat < 128 := by simp only [one, decide_eq_true_eq] at hc; omega
  have base : lead [c] = [] := by
    have g : gap [c] = 1 := by rw [gap, if_pos (show one (nth [c] 0) = true from hc)]
    rw [lead, drops_step gap gap_le _ (by omega), g]; exact drops_zero _ _ rfl
  intro n
  induction n with
  | zero => intro s h; rw [List.length_eq_zero_iff.1 (by omega : s.length = 0)]; exact base
  | succ n ih =>
    intro s h
    by_cases e : s = []
    · subst e; exact base
    have p : 0 < s.length := List.length_pos_iff.2 e
    by_cases g : gap s = 0
    · have g' : gap (s ++ [c]) = 0 := by
        have at0 : nth (s ++ [c]) 0 = nth s 0 := by rw [nth_append, if_pos p]
        have at_ : ∀ i, nth (s ++ [c]) i = nth s i ∨ nth (s ++ [c]) i < 128 := by
          intro i; rw [nth_append]; split
          · exact .inl rfl
          · refine .inr ?_
            by_cases z : i - s.length = 0
            · rw [z]; exact l
            · rw [nth_past _ _ (by rw [List.length_singleton]; omega)]; decide
        have a := at_ 1; have b := at_ 2
        obtain ⟨k1, k2, k3⟩ : one (nth s 0) = false ∧ duo (nth s 0) (nth s 1) = false ∧ trio (nth s 0) (nth s 1) (nth s 2) = false := by
          rcases gap_cases s with ⟨x, _⟩ | ⟨x, _⟩ | ⟨x, _⟩ | ⟨_, x⟩ <;> first | exact x | (rw [g] at x; cases x)
        have k := gap_cases (s ++ [c])
        rw [at0] at k
        rcases k with ⟨_, k⟩ | ⟨_, k⟩ | ⟨_, k⟩ | ⟨k, _⟩
        · rw [k1] at k; cases k
        · have h := k; simp only [duo, decide_eq_true_eq] at h
          rw [Or.resolve_right a (by omega), k2] at k; cases k
        · have h := k; simp only [trio, decide_eq_true_eq] at h
          rw [Or.resolve_right a (by omega), Or.resolve_right b (by omega), k3] at k; cases k
        · exact k
      rw [lead, lead, drops_zero _ _ g, drops_zero _ _ g', if_neg e]
    · have k := gap_le s
      have := ih (s.drop (gap s)) (by rw [List.length_drop]; omega)
      rw [lead, drops_step gap gap_le _ (by rw [gap_append _ _ g]; exact g), gap_append _ _ g, List.drop_append_of_le_length k]
      rw [show lead s = lead (s.drop (gap s)) from drops_step gap gap_le _ g]; exact this
theorem trim_append (c : BitVec 8) (s : Text) (h : one c.toNat = true) : trim (s ++ [c]) = trim s := by
  rw [trim, trim, lead_append c h _ s (Nat.le_refl _)]
  split
  · rename_i e; rw [e]
  · have r : (lead s ++ [c]).reverse = c :: (lead s).reverse := by simp
    have g : back (lead s ++ [c]).reverse = 1 := by rw [r, back, if_pos (show one (nth (c :: _) 0) = true from h)]
    rw [tail, tail, drops_step back back_le _ (by omega), g, r]; rfl

theorem trim_shorter (s : Text) : trim s = s ∨ (trim s).length < s.length := by
  obtain ⟨a, b, h⟩ := trim_part s
  by_cases l : (trim s).length < s.length
  · exact .inr l
  refine .inl ?_
  have e := congrArg List.length h
  rw [List.length_append, List.length_append] at e
  have ha : a = [] := List.length_eq_zero_iff.1 (by omega)
  have hb : b = [] := List.length_eq_zero_iff.1 (by omega)
  rw [ha, hb, List.nil_append, List.append_nil] at h; exact h.symm

/-- A string that starts and ends with other ASCII characters stays the same. -/
theorem trim_clean (s : Text) : s = [] ∨ ¬ (((s[0]?).getD 0).toNat < 128 ∧ one ((s[0]?).getD 0).toNat = false) ∨
    ¬ (((s[s.length - 1]?).getD 0).toNat < 128 ∧ one ((s[s.length - 1]?).getD 0).toNat = false) ∨ trim s = s := by
  by_cases e : s = []
  · exact .inl e
  have l : 0 < s.length := List.length_pos_iff.2 e
  by_cases a : nth s 0 < 128 ∧ one (nth s 0) = false
  · by_cases b : nth s (s.length - 1) < 128 ∧ one (nth s (s.length - 1)) = false
    · refine .inr (.inr (.inr (trim_same s ?_ ?_)))
      · rw [gap_ascii _ a.1, a.2]; rfl
      · have r := nth_reverse s 0 l
        rw [Nat.sub_zero] at r
        rw [back_ascii _ (by rw [r]; exact b.1), r, b.2]; rfl
    · exact .inr (.inr (.inl b))
  · exact .inr (.inl a)

theorem trim_known (s x v : Text) (h : s = x) (e : trim x = v) (y : Text) : ¬ y = s ∨ trim y = v := by
  by_cases same : y = s
  · exact .inr (by rw [same, h, e])
  · exact .inl same

/-- The result for a string of at most 2^63 - 1 bytes, or 2^31 - 1 on a computer with 32 bits. -/
theorem fits64 {n : Nat} (h : (n : Int) ≤ 9223372036854775807) : Fits 64 n := .inl ⟨rfl, by omega⟩
theorem fits32 {n : Nat} (h : (n : Int) ≤ 2147483647) : Fits 32 n := .inr ⟨rfl, by omega⟩

theorem enough {α : Type} {run : Nat → α} {v : α} {n : Nat} (h : ∀ f, n ≤ f → run f = v) : ∃ n, ∀ f, n ≤ f → run f = v := ⟨n, h⟩

/-- All terms of the goal and of what is known that are results of strings.TrimSpace. -/
def trims : TacticM (Array Expr) := do
  let mut out := #[]
  for e in ← allTerms do
    if e.isAppOfArity ``trim 1 && !e.hasLooseBVars && !out.contains e then out := out.push e
  return out

theorem element_le {xs : List Text} {m : Int} (h : ∀ x ∈ xs, (x.length : Int) ≤ m) (z : 0 ≤ m) (i : Nat) : (((xs[i]?).getD []).length : Int) ≤ m := by
  cases e : xs[i]? with
  | none => exact z
  | some x => exact h x (List.mem_of_getElem? e)

/-- The result of the call `run s f f init…` for all large enough `f`, and the
proof `∃ n, ∀ f, n ≤ f → run s f f init… = done result`. `short` proves that a
string is not longer than Go allows. -/
def trimResult? (run : Name) (s : Expr) (init : Array Expr) (short : Expr → TacticM (Option Expr)) : TacticM (Option (Expr × Expr)) := do
  let n := run.getPrefix
  let env ← getEnv
  unless #[callee n 0, callee n 1].all (fun c => env.contains (c ++ `implementation)) && env.contains (n ++ `byteTable0) do return none
  let some step := env.find? (n ++ `step) | return none
  let some body := step.value? | return none
  let wide := (body.find? fun e => e.isAppOf ``BitVec.ofInt && e.getAppArgs[0]?.any (·.nat? == some 64)).isSome
  let name := (← Term.getDeclName?).getD .anonymous ++ n ++ `trims
  unless env.contains name do let _ ← withLCtx {} {} do linkTrim n (← if wide then `(64) else `(32))
  -- Without this, the search would go on for minutes in Go's tables.
  let long {α : Type} : TacticM α := throwError "a string may be longer than Go allows"
  let size := mkApp2 (mkConst ``List.length [0]) (mkApp (mkConst ``BitVec) (toExpr 8)) s
  let some small ← short (← mkAppM ``LE.le #[← mkAppOptM ``Nat.cast #[mkConst ``Int, none, size], toExpr (if wide then 9223372036854775807 else 2147483647 : Int)]) | long
  let fits := mkApp2 (mkConst (if wide then ``fits64 else ``fits32)) size small
  let whole := mkApp2 (mkConst name) s fits
  let result ← match ← bytes? s with
    | some cs => mkListLit (mkApp (mkConst ``BitVec) (toExpr 8)) ((trim cs).map toExpr)
    | none => pure (mkApp (mkConst ``trim) s)
  -- The rule prover checks that this is the call that it looks at.
  let #[a, b, c, d, e, _] := init | return none
  let ok ← (pure (a.isConstOf ``Bool.false) <&&> isDefEq b s <&&> isDefEq c (toExpr (-1 : Int)) <&&> isDefEq d s <&&>
    do isDefEq e (← mkAppOptM ``Nat.cast #[mkConst ``Int, none, size]))
  unless ok do return none
  let call ← forallTelescope (← inferType whole) fun xs e => do
    let some (_, call, _) := e.eq? | throwError "no call"
    mkLambdaFVars xs[:1] call
  return some (result, ← mkAppOptM ``enough #[none, call, none, none, whole])

/-- Add what is known about each result. -/
elab "trim_facts" : tactic => do
  let all ← trims
  if all.isEmpty then throwError "no result"
  for e in all do
    let s := e.appArg!
    learn (mkAppM ``trim_le #[s])
    learn (mkAppM ``trim_filled #[s])
    learn (mkAppM ``trim_shorter #[s])
    if (← allTerms).any fun x => x.isAppOf ``GetElem?.getElem? && x.getAppArgs.contains s then learn (mkAppM ``trim_clean #[s])
  -- Strings that are known to be some constant
  for d in (← withMainContext getLCtx).decls.toArray.reduceOption do
    if d.isImplementationDetail then continue
    let some (_, a, b) := (← instantiateMVars d.type).eq? | continue
    for (x, value, h) in [(a, b, pure d.toExpr), (b, a, mkEqSymm d.toExpr)] do
      let some cs ← bytes? value | continue
      if (← bytes? x).isSome then continue
      let result ← mkListLit (mkApp (mkConst ``BitVec) (toExpr 8)) ((trim cs).map toExpr)
      for e in all do
        let y := e.appArg!
        if (← bytes? y).isSome then continue
        learn do
          let known ← mkExpectedTypeHint (← mkEqRefl result) (← mkEq (mkApp (mkConst ``trim) value) result)
          if x == y then mkEqTrans (← mkCongrArg (mkConst ``trim) (← h)) known
          else return mkAppN (mkConst ``trim_known) #[x, value, result, ← h, known, y]

theorem wrap64 (x : Int) (h : -9223372036854775808 ≤ x ∧ x < 9223372036854775808) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
theorem wrap32 (x : Int) (h : -2147483648 ≤ x ∧ x < 2147483648) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
theorem before (n : Nat) : Int.toNat ((n : Int) - 1) = n - 1 := by omega

/-- Consider for each result that it is empty, and that it is not. -/
elab "trim_split" : tactic => withMainContext do
  let some d := (← getLCtx).decls.toArray.reduceOption.find? (·.type.isAppOfArity ``filled 1) | throwError "no result"
  let result := (← instantiateMVars d.type).appArg!
  let (h, r) := (← Term.exprToSyntax d.toExpr, ← Term.exprToSyntax result)
  evalTactic (← `(tactic| rcases $h:term with empty | ⟨size, first, last⟩))
  let gs ← (← getGoals).toArray.mapM (·.tryClear d.fvarId)
  let some g := gs[0]? | return
  setGoals [g]
  evalTactic (← `(tactic| (try simp only [‹$r = []›, List.getElem?_nil, List.length_nil, reduceCtorEq] at *)))
  setGoals ((← getGoals) ++ gs[1:].toArray.toList)

macro "trim_end" : tactic => `(tactic| (
  (try simp only [one, decide_eq_false_iff_not, decide_eq_true_eq, bitvec_to_nat, BitVec.toNat_eq, BitVec.lt_def, BitVec.le_def,
    BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat, Nat.reduceMod, Nat.reducePow, ne_eq, Classical.not_not, gt_iff_lt, ge_iff_le] at *)
  first
    | omega
    | (simp_all; done)
    | (simp_all; omega)
    | grind))

/-- Turn the goal into a fact and add what is known about the results. -/
macro "trim_start" : tactic => `(tactic| (
  apply Classical.byContradiction
  intro wrong
  (try simp (discharger := decide) only [trim_twice, trim_nil, trim_space, trim_append, List.cons_append, List.nil_append,
    Int.reduceToNat, eq_self, ne_eq, Classical.not_not, not_false_eq_true] at *)
  (try trim_facts)
  (try simp (discharger := omega) only [wrap64, wrap32, before] at *)))

macro "trim_rule" : tactic => `(tactic| (
  trim_start
  (repeat' split_if) <;> (repeat' trim_split) <;> trim_end))

end RuleTrim
