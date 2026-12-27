import Model

set_option exponentiation.threshold 2048

/- Which floating-point numbers are whole, for proofs about math.Floor, math.Ceil
   and math.Trunc. A float64 is its 64 bits. `value` is the number they mean, as a
   multiple of 2^-1074, the smallest positive one. -/
namespace FloatWhole

/-- The size of a finite number. n is its bits without the sign. -/
def size (n : Nat) : Nat :=
  if n / 4503599627370496 ≤ 1 then n
  else (4503599627370496 + n % 4503599627370496) * 2 ^ (n / 4503599627370496 - 1)

def value (x : BitVec 64) : Int :=
  if x.toNat < 9223372036854775808 then (size x.toNat : Int)
  else -(size (x.toNat % 9223372036854775808) : Int)

/-- Neither an infinity nor a NaN. -/
def Finite (x : BitVec 64) : Prop := x.toNat % 9223372036854775808 < 9218868437227405312

def digits : Nat := 1074

/-- The number 1. -/
def one : Nat := 2 ^ digits

/-- r is x, rounded to a multiple of 1 by `whole`. It has the sign of x, also if it
is zero. An infinity and a NaN stay as they are. -/
def Rounds (whole : Int → Int) (x r : BitVec 64) : Prop :=
  (¬ Finite x → r = x) ∧
  (Finite x → Finite r ∧ r.msb = x.msb ∧ value r = one * whole (value x))

theorem one_pos : 0 < one := Nat.two_pow_pos _

/-- The bits of the number without its fraction. -/
def drop (n : Nat) : Nat :=
  if n < 4607182418800017408 then 0
  else if n < 4841369599423283200 then n - n % 2 ^ (1075 - n / 4503599627370496)
  else n

theorem pow_split {a b c : Nat} (h : a + b = c) : 2 ^ c = 2 ^ a * 2 ^ b := by rw [← h, Nat.pow_add]

theorem drop_le (n : Nat) : drop n ≤ n := by
  unfold drop; split
  · omega
  · split <;> omega

theorem size_small {n : Nat} (h : n < 4607182418800017408) : size n < one := by
  unfold one size
  split
  · exact Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (n := 2) (by decide) (show 64 ≤ digits by decide))
  · rw [pow_split (show 53 + 1021 = digits by rfl)]
    exact Nat.mul_lt_mul_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.two_pow_pos _)

theorem size_normal {q r : Nat} (hq : 1 < q) (hr : r < 4503599627370496) :
    size (4503599627370496 * q + r) = (4503599627370496 + r) * 2 ^ (q - 1) := by
  have a : (4503599627370496 * q + r) / 4503599627370496 = q := by omega
  have b : (4503599627370496 * q + r) % 4503599627370496 = r := by omega
  unfold size; rw [a, b, if_neg (by omega)]

/-- Dropping the fraction in the bits drops it from the number. -/
theorem size_drop (n : Nat) : size (drop n) = one * (size n / one) := by
  by_cases small : n < 4607182418800017408
  · rw [Nat.div_eq_of_lt (size_small small), drop, if_pos small, Nat.mul_zero]; rfl
  obtain ⟨q, r, hr, e⟩ : ∃ q r, r < 4503599627370496 ∧ n = 4503599627370496 * q + r :=
    ⟨n / 4503599627370496, n % 4503599627370496, Nat.mod_lt _ (by decide), by omega⟩
  subst e
  have dq : (4503599627370496 * q + r) / 4503599627370496 = q := by omega
  unfold drop
  rw [if_neg small, dq]
  split
  · next h =>
    generalize hk : 1075 - q = k
    have kle : k ≤ 52 := by omega
    have p : 4503599627370496 = 2 ^ k * 2 ^ (52 - k) := pow_split (c := 52) (by omega)
    have o : one = 2 ^ k * 2 ^ (q - 1) := by unfold one; exact pow_split (by unfold digits; omega)
    have pos := Nat.two_pow_pos k
    have m1 : (4503599627370496 * q + r) % 2 ^ k = r % 2 ^ k := by
      rw [show 4503599627370496 * q = 2 ^ k * (2 ^ (52 - k) * q) by rw [← Nat.mul_assoc, ← p], Nat.mul_add_mod]
    have m2 : (4503599627370496 + r) % 2 ^ k = r % 2 ^ k := by
      have : 4503599627370496 + r = 2 ^ k * 2 ^ (52 - k) + r := by rw [← p]
      rw [this, Nat.mul_add_mod]
    have le := Nat.mod_le r (2 ^ k)
    rw [m1, show 4503599627370496 * q + r - r % 2 ^ k = 4503599627370496 * q + (r - r % 2 ^ k) by omega,
      size_normal (by omega) (by omega), size_normal (by omega) hr, o,
      Nat.mul_div_mul_right _ _ (Nat.two_pow_pos (q - 1))]
    have := Nat.div_add_mod (4503599627370496 + r) (2 ^ k)
    rw [m2] at this
    rw [show 4503599627370496 + (r - r % 2 ^ k) = 2 ^ k * ((4503599627370496 + r) / 2 ^ k) by omega]
    ac_rfl
  · rw [size_normal (by omega) hr]
    have o : 2 ^ (q - 1) = one * 2 ^ (q - 1 - digits) := by unfold one; exact pow_split (by unfold digits; omega)
    rw [o, show (4503599627370496 + r) * (one * 2 ^ (q - 1 - digits)) = one * ((4503599627370496 + r) * 2 ^ (q - 1 - digits)) by exact Nat.mul_left_comm ..,
      Nat.mul_div_cancel_left _ one_pos]

/-- Every whole number up to 2^52 is a float64. -/
theorem whole_exists {k : Nat} (pos : 0 < k) (h : k ≤ 4503599627370496) :
    ∃ n, n < 9218868437227405312 ∧ 0 < n ∧ size n = one * k := by
  have low := Nat.log2_self_le (n := k) (by omega)
  have high := Nat.lt_log2_self (n := k)
  generalize k.log2 = l at low high
  have l52 : l ≤ 52 := by
    by_cases c : l ≤ 52
    · exact c
    · have := Nat.pow_le_pow_right (n := 2) (by decide) (show 53 ≤ l by omega); omega
  have p : 4503599627370496 = 2 ^ l * 2 ^ (52 - l) := pow_split (c := 52) (by omega)
  have a : 4503599627370496 ≤ k * 2 ^ (52 - l) := by rw [p]; exact Nat.mul_le_mul_right _ low
  have b : k * 2 ^ (52 - l) < 9007199254740992 := by
    have := Nat.mul_lt_mul_of_pos_right high (Nat.two_pow_pos (52 - l))
    rw [Nat.pow_succ, Nat.mul_right_comm, ← p] at this; exact this
  refine ⟨4503599627370496 * (1023 + l) + (k * 2 ^ (52 - l) - 4503599627370496), by omega, by omega, ?_⟩
  rw [size_normal (by omega) (by omega), Nat.add_sub_cancel' a]
  have o : one = 2 ^ (52 - l) * 2 ^ (1023 + l - 1) := by unfold one; exact pow_split (by unfold digits; omega)
  rw [o]; generalize 2 ^ (52 - l) = a, 2 ^ (1023 + l - 1) = b; ac_rfl

/-! ### Go's bit operations, in terms of the number without its sign -/

def mag (x : BitVec 64) : Nat := x.toNat % 9223372036854775808
def signed (x : BitVec 64) : Nat := if x.msb then 9223372036854775808 else 0

theorem parts (x : BitVec 64) : x.toNat = mag x + signed x := by
  have := x.isLt
  unfold mag signed; rw [BitVec.msb_eq_decide]; simp only [decide_eq_true_eq]; split <;> omega

theorem mag_lt (x : BitVec 64) : mag x < 9223372036854775808 := Nat.mod_lt _ (by decide)

/-- A number is its sign and its size. -/
theorem ext {x y : BitVec 64} (s : x.msb = y.msb) (m : mag x = mag y) : x = y := by
  apply BitVec.eq_of_toNat_eq; rw [parts x, parts y, m]; unfold signed; rw [s]

theorem of_nat {n : Nat} (h : n < 9223372036854775808) :
    mag (BitVec.ofNat 64 n) = n ∧ (BitVec.ofNat 64 n).msb = false := by
  constructor
  · unfold mag; rw [BitVec.toNat_ofNat]; omega
  · rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]; simp; omega

theorem value_eq (x : BitVec 64) : value x = if x.msb then -(size (mag x) : Int) else size (mag x) := by
  have := x.isLt
  have p := parts x
  unfold value signed at *
  cases h : x.msb <;> simp only [h, Bool.false_eq_true, if_false, if_true] at p ⊢
  · rw [if_pos (by have := mag_lt x; omega)]; congr 2
  · rw [if_neg (by omega)]; rfl

/-- math.Copysign, and math.Abs for a sign of 0. -/
def copysign (f sign : BitVec 64) : BitVec 64 :=
  (f &&& (~~~9223372036854775808)) ||| (sign &&& 9223372036854775808)

theorem bit_sign (i : Nat) (h : i < 64) : (9223372036854775808#64)[i] = decide (i = 63) := by
  revert i; decide

theorem copysign_msb (f s : BitVec 64) : (copysign f s).msb = s.msb := by
  unfold copysign; simp [BitVec.msb_eq_getLsbD_last]

theorem abs_eq (f : BitVec 64) : (f &&& (~~~9223372036854775808#64)).toNat = mag f := by
  have : f &&& (~~~9223372036854775808#64) = (f.setWidth 63).setWidth 64 := by
    apply BitVec.eq_of_getElem_eq; intro i h
    have b := bit_sign i h
    simp only [BitVec.getElem_and, BitVec.getElem_not, b, BitVec.getElem_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_eq_getElem h]
    by_cases c : i = 63
    · subst c; simp
    · have : i < 63 := by omega
      simp [c, this]
  rw [this]; simp [mag]; have := f.isLt; omega

theorem copysign_mag (f s : BitVec 64) : mag (copysign f s) = mag f := by
  have h : (copysign f s) &&& (~~~9223372036854775808#64) = f &&& (~~~9223372036854775808#64) := by
    apply BitVec.eq_of_getElem_eq; intro i h
    have b := bit_sign i h
    simp only [copysign, BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not, BitVec.ofNat_eq_ofNat, b]
    cases f[i] <;> cases s[i] <;> cases decide (i = 63) <;> rfl
  rw [← abs_eq, h, abs_eq]

theorem neg_msb (x : BitVec 64) : (9223372036854775808 + x).msb = !x.msb := by
  have := x.isLt
  rw [BitVec.msb_eq_decide, BitVec.msb_eq_decide, BitVec.toNat_add]
  by_cases h : 9223372036854775808 ≤ x.toNat <;> simp [h] <;> omega

theorem neg_mag (x : BitVec 64) : mag (9223372036854775808 + x) = mag x := by
  unfold mag; rw [BitVec.toNat_add]; show (9223372036854775808 + x.toNat) % _ % _ = _; omega

theorem mask_low (x : BitVec 64) {k : Nat} (h : k ≤ 52) :
    (x &&& (~~~(((1 : BitVec 64) <<< k) - 1))).toNat = x.toNat - x.toNat % 2 ^ k := by
  have small := Nat.pow_le_pow_right (n := 2) (by decide) h
  have pos := Nat.two_pow_pos k
  have m : (((1 : BitVec 64) <<< k) - 1).toNat = 2 ^ k - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft]
    show (2 ^ 64 - 1 + 1 <<< k % 2 ^ 64) % 2 ^ 64 = _
    rw [Nat.shiftLeft_eq, Nat.one_mul]; omega
  generalize ((1 : BitVec 64) <<< k) - 1 = b at m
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

/-! ### Go's comparisons -/
open Vergo

theorem lt_iff (a b : BitVec 64) : Float64.lt a b ↔ mag a ≤ 9218868437227405312 ∧ mag b ≤ 9218868437227405312 ∧
    (if a.msb then -(mag a : Int) else mag a) < (if b.msb then -(mag b : Int) else mag b) := by
  have pa := parts a; have pb := parts b
  have := mag_lt a; have := mag_lt b
  unfold Float64.lt Vergo.Float.lt Vergo.Float.isNaN Vergo.Float.rank signed at *
  change ¬ (_ < mag a) ∧ ¬ (_ < mag b) ∧ _ ↔ _
  cases ha : a.msb <;> cases hb : b.msb <;> simp only [ha, hb, Bool.false_eq_true, if_false, if_true] at pa pb ⊢ <;> split <;> split <;> omega

theorem eq_iff (a b : BitVec 64) : Float64.eq a b ↔ mag a ≤ 9218868437227405312 ∧ mag b ≤ 9218868437227405312 ∧
    (if a.msb then -(mag a : Int) else mag a) = (if b.msb then -(mag b : Int) else mag b) := by
  have pa := parts a; have pb := parts b
  have := mag_lt a; have := mag_lt b
  unfold Float64.eq Vergo.Float.eq Vergo.Float.isNaN Vergo.Float.rank signed at *
  change ¬ (_ < mag a) ∧ ¬ (_ < mag b) ∧ _ ↔ _
  cases ha : a.msb <;> cases hb : b.msb <;> simp only [ha, hb, Bool.false_eq_true, if_false, if_true] at pa pb ⊢ <;> split <;> split <;> omega

theorem abs_parts (x : BitVec 64) : ∀ y, x &&& (~~~9223372036854775808) = y → y.msb = false ∧ mag y = mag x := by
  rintro y rfl
  constructor
  · show (x &&& (~~~9223372036854775808#64)).msb = _; simp [BitVec.msb_eq_getLsbD_last]
  · show (x &&& (~~~9223372036854775808#64)).toNat % _ = _; rw [abs_eq]; have := mag_lt x; omega

theorem tdiv_size (a b : Nat) : (a : Int).tdiv b = ((a / b : Nat) : Int) := rfl

/-! ### math.Trunc -/

/-- The exponent of x in a Go uint of w bits. -/
def exponent (w : Nat) (x : BitVec 64) : BitVec w := ((BitVec.ofNat w (x >>> (52 : Nat)).toNat) &&& 2047) - 1023

/-- Go's math.trunc. -/
def trunc (w : Nat) (x : BitVec 64) : BitVec 64 :=
  if Float64.lt (x &&& (~~~9223372036854775808)) (4607182418800017408 : BitVec 64) then copysign 0 x
  else if exponent w x < 52 then x &&& (~~~((if (52 - exponent w x).toNat < 64 then ((1 : BitVec 64) <<< (52 - exponent w x).toNat) else 0) - 1))
  else x

theorem exponent_eq {w : Nat} (hw : w = 32 ∨ w = 64) (x : BitVec 64) (h : 4607182418800017408 ≤ mag x) :
    (exponent w x).toNat = mag x / 4503599627370496 - 1023 := by
  have q : ((BitVec.ofNat w (x >>> (52 : Nat)).toNat) &&& 2047).toNat = mag x / 4503599627370496 := by
    have := Nat.and_two_pow_sub_one_eq_mod ((x.toNat >>> 52) % 2 ^ w) 11
    have := x.isLt
    rcases hw with rfl | rfl <;>
      (rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight]
       refine Eq.trans this ?_
       rw [Nat.shiftRight_eq_div_pow]; unfold mag; omega)
  have := mag_lt x
  unfold exponent
  rcases hw with rfl | rfl <;>
    (rw [BitVec.toNat_sub, q]; first | (show (2 ^ 32 - 1023 + _) % 2 ^ 32 = _; omega) | (show (2 ^ 64 - 1023 + _) % 2 ^ 64 = _; omega))

theorem trunc_parts {w : Nat} (hw : w = 32 ∨ w = 64) (x : BitVec 64) :
    (trunc w x).msb = x.msb ∧ mag (trunc w x) = drop (mag x) := by
  have lt := mag_lt x
  unfold trunc drop
  have test : Float64.lt (x &&& (~~~9223372036854775808)) (4607182418800017408 : BitVec 64) ↔ mag x < 4607182418800017408 := by
    generalize h : x &&& (~~~9223372036854775808) = y
    have ⟨a, b⟩ := abs_parts x y h
    rw [lt_iff, a, b, show mag (4607182418800017408 : BitVec 64) = 4607182418800017408 by decide,
      show (4607182418800017408 : BitVec 64).msb = false by decide]
    simp only [Bool.false_eq_true, if_false]; omega
  by_cases small : mag x < 4607182418800017408
  · rw [if_pos (test.2 small), if_pos small]
    exact ⟨copysign_msb .., copysign_mag ..⟩
  · rw [if_neg (fun h => small (test.1 h)), if_neg small]
    have e := exponent_eq hw x (by omega)
    have below : exponent w x < 52 ↔ mag x < 4841369599423283200 := by
      rw [BitVec.lt_def, e]
      rcases hw with rfl | rfl
      · rw [show (52 : BitVec 32).toNat = 52 from rfl]; omega
      · rw [show (52 : BitVec 64).toNat = 52 from rfl]; omega
    by_cases c : mag x < 4841369599423283200
    · rw [if_pos (below.2 c), if_pos c]
      have k : (52 - exponent w x).toNat = 1075 - mag x / 4503599627370496 := by
        rcases hw with rfl | rfl
        · rw [BitVec.toNat_sub, e, show (52 : BitVec 32).toNat = 52 from rfl]; omega
        · rw [BitVec.toNat_sub, e, show (52 : BitVec 64).toNat = 52 from rfl]; omega
      have k52 : 1075 - mag x / 4503599627370496 ≤ 52 := by omega
      rw [k, if_pos (by omega)]
      have t := mask_low x k52
      generalize 1075 - mag x / 4503599627370496 = j at t k52
      generalize (x &&& (~~~(((1 : BitVec 64) <<< j) - 1))) = y at t
      have d : (9223372036854775808 : Nat) = 2 ^ j * 2 ^ (63 - j) := pow_split (c := 63) (by omega)
      have r : x.toNat % 2 ^ j = mag x % 2 ^ j := by
        unfold mag; rw [d, Nat.mod_mul_right_mod]
      have := Nat.mod_le (mag x) (2 ^ j)
      have p := parts x
      have l := x.isLt
      rw [r] at t
      have pow := Nat.pow_le_pow_right (n := 2) (by decide) k52
      have rem := Nat.mod_lt (mag x) (Nat.two_pow_pos j)
      constructor
      · rw [BitVec.msb_eq_decide, t]
        unfold signed at p
        cases h : x.msb <;> simp only [h, Bool.false_eq_true, if_false, if_true] at p
        · simp; omega
        · simp; omega
      · show y.toNat % _ = _
        rw [t]
        unfold signed at p
        split at p <;> omega
    · rw [if_neg (fun h => c (below.1 h)), if_neg c]; exact ⟨rfl, rfl⟩

theorem trunc_rounds {w : Nat} (hw : w = 32 ∨ w = 64) (x : BitVec 64) :
    Rounds (fun v => v.tdiv one) x (trunc w x) := by
  have ⟨s, m⟩ := trunc_parts hw x
  constructor
  · intro special
    refine ext s (m.trans ?_)
    have : ¬ mag x < 9218868437227405312 := special
    unfold drop; rw [if_neg (by omega), if_neg (by omega)]
  · intro (h : mag x < _)
    refine ⟨?_, s, ?_⟩
    · show mag (trunc w x) < _
      rw [m]; exact Nat.lt_of_le_of_lt (drop_le _) h
    · rw [value_eq, value_eq, s, m, size_drop]
      show _ = (one : Int) * (Int.tdiv _ one)
      split
      · rw [Int.neg_tdiv, tdiv_size, Int.mul_neg]; rfl
      · rw [tdiv_size]; rfl

/-! ### Vergo's own definitions, which are in FloatArith.lean -/

/-- Vergo.Float.down has no case for numbers that are whole already. -/
theorem drop_eq (n : Nat) :
    drop n = if n < 4607182418800017408 then 0 else n - n % 2 ^ (1075 - n / 4503599627370496) := by
  unfold drop
  split
  · rfl
  · split
    · rfl
    · rw [show 1075 - n / 4503599627370496 = 0 by omega, Nat.pow_zero, Nat.mod_one, Nat.sub_zero]

theorem drop_lt (x : BitVec 64) : drop (mag x) < 9223372036854775808 :=
  Nat.lt_of_le_of_lt (drop_le _) (mag_lt x)

/-- The parts of a number that Vergo.Float.whole puts together from the sign of x and
    p or q. -/
theorem sign_parts {p q : Nat → Nat} (x : BitVec 64) (hp : p (mag x) < 9223372036854775808) (hq : q (mag x) < 9223372036854775808) :
    (BitVec.ofNat 64 (if x.toNat < 9223372036854775808 then p x.toNat else 9223372036854775808 + q (x.toNat % 9223372036854775808))).msb = x.msb ∧
      mag (BitVec.ofNat 64 (if x.toNat < 9223372036854775808 then p x.toNat else 9223372036854775808 + q (x.toNat % 9223372036854775808))) =
        if x.msb then q (mag x) else p (mag x) := by
  have px := parts x
  have lt := mag_lt x
  have e : (if x.toNat < 9223372036854775808 then p x.toNat else 9223372036854775808 + q (x.toNat % 9223372036854775808)) =
      if x.msb then 9223372036854775808 + q (mag x) else p (mag x) := by
    unfold signed at px
    cases s : x.msb <;> simp only [s, Bool.false_eq_true, if_false, if_true] at px ⊢
    · rw [if_pos (by omega), px]; rfl
    · rw [if_neg (by omega)]; rfl
  rw [e]
  generalize p (mag x) = p, q (mag x) = q at *
  cases x.msb <;> simp only [Bool.false_eq_true, if_false, if_true]
  · exact (of_nat hp).symm
  · constructor
    · rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]; simp; omega
    · unfold mag; rw [BitVec.toNat_ofNat]; omega

end FloatWhole
