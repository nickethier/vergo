import RuleText

/- Go's utf8.DecodeRuneInString is `decode`. The model of a function that calls it
   has a copy of it, which the proofs about strings.TrimSpace, strings.ToLower
   and strings.ToUpper replace. -/
namespace RuleRune
open Lean Meta Elab Tactic RuleArithmetic RuleText

/-- The byte at an index, 0 past the end. -/
def nth (s : Text) (i : Nat) : Nat := ((s[i]?).getD 0).toNat

theorem decode_getD (s : Text) (i : Nat) : (s[i]?.map BitVec.toNat |>.getD 0) = ((s[i]?).getD 0).toNat := by
  cases s[i]? <;> rfl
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

theorem decode_size (s : Text) (h : 0 < s.length) : 1 ≤ (decode s).2 ∧ (decode s).2 ≤ 4 ∧ (decode s).2 ≤ s.length ∧ (decode s).1 ≤ 1114111 := by
  have p1 := nth_past s 1; have p2 := nth_past s 2; have p3 := nth_past s 3
  have l0 := nth_lt s 0
  rw [decode_nth s h]
  repeat' split
  all_goals (simp only []; omega)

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

/-- The model of utf8.DecodeRuneInString. -/
def goRune {O : Type} (done : Int × Int → O) (panic : O) (call : Text → (Int × Int → O) → O) (s : Text) : O :=
  (if s ≠ ([] : List (BitVec 8)) then (if 0 ≤ 0 ∧ 0 < (s.length : Int) then (if ((s[(Int.toNat 0)]?).getD 0) < 128 then (if 0 ≤ 0 ∧ 0 < (s.length :
    Int) then (done ((BitVec.ofNat 32 ((s[(Int.toNat 0)]?).getD 0).toNat).toInt, 1)) else panic) else (call s (fun bound0 => (done (bound0.1,
    bound0.2))))) else panic) else (call s (fun bound1 => (done (bound1.1, bound1.2)))))

theorem goRune_eq {S : Type} (done : Int × Int → S) (panic : S) (call : Text → (Int × Int → S) → S) (s : Text)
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

/-! ### Finding the function in a generated model -/

/-- Keep the proof of `goal` as a theorem, because a rule can come to the same
function in several ways. -/
def keep (part : Name) (goal : Term) (t : TacticM Syntax) : TacticM Term := do
  let (type, value) ← proof goal t
  -- Lean allows only names inside that of the theorem that it checks.
  let name := (← Term.getDeclName?).getD .anonymous ++ part
  addDecl (.thmDecl { name, levelParams := [], type, value })
  return mkIdent (`_root_ ++ name)

/-- The callee of a function. The numbers are those of its calls in Go's source. -/
def callee (n : Name) (i : Nat) : Name := n.str s!"Callee{i}"

def bind := mkIdent `Vergo.Run.bind
def outcome := mkIdent `Vergo.Outcome.bind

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

end RuleRune
