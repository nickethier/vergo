import Model
import FloatWhole

set_option exponentiation.threshold 2048

/- The two sums in Go's math.Floor are exact, or keep apart what has a fraction. -/
namespace FloatStep
open Vergo FloatWhole

abbrev F := Vergo.Float.format64

theorem size_eq (n : Nat) : Vergo.Float.size F n = size n := rfl

theorem log2_eq {n k : Nat} (low : 2 ^ k ≤ n) (high : n < 2 ^ (k + 1)) : Nat.log2 n = k := by
  have nz : n ≠ 0 := by have := Nat.two_pow_pos k; omega
  have a := (Nat.le_log2 nz).2 low
  have b := (Nat.log2_lt nz).2 high
  omega

theorem log2_spec (i n : Nat) : Vergo.Float.log2 i n = Nat.log2 n := by
  induction i generalizing n with
  | zero =>
    unfold Vergo.Float.log2
    split
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl
      · unfold Nat.log2; rfl
      · exact (log2_eq (by decide) (by decide)).symm
    · rfl
  | succ i ih =>
    unfold Vergo.Float.log2
    split
    · next h =>
      rw [ih]
      have pos := Nat.two_pow_pos (2 ^ i)
      have qz : n / 2 ^ 2 ^ i ≠ 0 := by
        have := (Nat.le_div_iff_mul_le (x := 1) (y := n) pos).2 (by omega)
        omega
      symm
      apply log2_eq
      · rw [Nat.pow_add, Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le pos).1 (Nat.log2_self_le qz)
      · have := Nat.lt_log2_self (n := n / 2 ^ 2 ^ i)
        rw [Nat.add_assoc, Nat.pow_add, Nat.mul_comm]
        exact (Nat.div_lt_iff_lt_mul pos).1 this
    · exact ih n

theorem nearest_exact (a d : Nat) (h : 0 < d) : Vergo.Float.nearest (a * d) d = a := by
  unfold Vergo.Float.nearest
  rw [Nat.mul_mod_left, Nat.mul_div_cancel _ h, if_neg (by omega)]

/-- Rounding does not change a number that is a float64. -/
theorem round_size {n : Nat} (h : n < 9218868437227405312) : Vergo.Float.round F (size n) 1 = n := by
  unfold Vergo.Float.round
  show min 9218868437227405312 (4503599627370496 * (Vergo.Float.log2 12 (size n / 1) - 52) + Vergo.Float.nearest (size n) (1 * 2 ^ (Vergo.Float.log2 12 (size n / 1) - 52))) = n
  rw [log2_spec, Nat.div_one, Nat.one_mul]
  by_cases c : n / 4503599627370496 ≤ 1
  · have s : size n = n := by unfold size; rw [if_pos c]
    have k : Nat.log2 n - 52 = 0 := by
      by_cases z : n = 0
      · subst z; unfold Nat.log2; rfl
      · have := (Nat.log2_lt z (k := 53)).2 (by omega); omega
    rw [s, k]
    have := nearest_exact n 1 (by decide)
    simp only [Nat.mul_one] at this
    rw [Nat.pow_zero, this]; omega
  · obtain ⟨q, r, hr, e⟩ : ∃ q r, r < 4503599627370496 ∧ n = 4503599627370496 * (q + 2) + r :=
      ⟨n / 4503599627370496 - 2, n % 4503599627370496, Nat.mod_lt _ (by decide), by omega⟩
    subst e
    rw [size_normal (by omega) hr, show q + 2 - 1 = q + 1 by omega]
    have log : Nat.log2 ((4503599627370496 + r) * 2 ^ (q + 1)) = 52 + (q + 1) := by
      apply log2_eq
      · rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ (by omega)
      · rw [show 2 ^ (52 + (q + 1) + 1) = 2 ^ 53 * 2 ^ (q + 1) by rw [← Nat.pow_add]; congr 1; omega]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
    rw [log, show 52 + (q + 1) - 52 = q + 1 by omega, nearest_exact _ _ (Nat.two_pow_pos _)]
    omega

theorem round_le (a : Nat) : Vergo.Float.round F a 1 ≤ 9218868437227405312 := Nat.min_le_left ..

/-- A sum that is not zero does not become zero. -/
theorem round_pos {a : Nat} (h : 0 < a) : 0 < Vergo.Float.round F a 1 := by
  unfold Vergo.Float.round
  show 0 < min 9218868437227405312 (4503599627370496 * (Vergo.Float.log2 12 (a / 1) - 52) + Vergo.Float.nearest a (1 * 2 ^ (Vergo.Float.log2 12 (a / 1) - 52)))
  rw [Nat.one_mul]
  by_cases k : Vergo.Float.log2 12 (a / 1) - 52 = 0
  · rw [k]
    have := nearest_exact a 1 (by decide)
    simp only [Nat.mul_one] at this
    rw [Nat.pow_zero, this]; omega
  · omega

theorem add_same {m n : Nat} (hm : m < 9218868437227405312) (hn : n < 9218868437227405312) (pos : 0 < size m + size n) :
    Vergo.Float.add F m n = Vergo.Float.round F (size m + size n) 1 := by
  have vm : Vergo.Float.value F m = (size m : Int) := by unfold Vergo.Float.value; exact if_pos (show m < 9223372036854775808 by omega)
  have vn : Vergo.Float.value F n = (size n : Int) := by unfold Vergo.Float.value; exact if_pos (show n < 9223372036854775808 by omega)
  unfold Vergo.Float.add
  show (if 9218868437227405312 < m % 9223372036854775808 ∨ 9218868437227405312 < n % 9223372036854775808 then _
    else if m % 9223372036854775808 = 9218868437227405312 then _ else if n % 9223372036854775808 = 9218868437227405312 then _ else _) = _
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), vm, vn]
  show (if _ then _ else if _ then Vergo.Float.round F _ 1 else _) = _
  rw [if_neg (by omega), if_pos (by omega)]
  congr 1

theorem add_other {m n : Nat} (hm : m < 9218868437227405312) (hn : n < 9218868437227405312) (le : size n ≤ size m) :
    Vergo.Float.add F m (9223372036854775808 + n) = if size m = size n then 0 else Vergo.Float.round F (size m - size n) 1 := by
  have r : (9223372036854775808 + n) % 9223372036854775808 = n := by omega
  have vm : Vergo.Float.value F m = (size m : Int) := by unfold Vergo.Float.value; exact if_pos (show m < 9223372036854775808 by omega)
  have vn : Vergo.Float.value F (9223372036854775808 + n) = -(size n : Int) := by
    unfold Vergo.Float.value
    exact (if_neg (show ¬ 9223372036854775808 + n < 9223372036854775808 by omega)).trans
      (congrArg (fun k => -((size k : Nat) : Int)) r)
  unfold Vergo.Float.add
  show (if 9218868437227405312 < m % 9223372036854775808 ∨ 9218868437227405312 < (9223372036854775808 + n) % 9223372036854775808 then _
    else if m % 9223372036854775808 = 9218868437227405312 then _ else if (9223372036854775808 + n) % 9223372036854775808 = 9218868437227405312 then _ else _) = _
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), vm, vn]
  by_cases e : size m = size n
  · rw [if_pos e]
    show (if _ then (if m = 9223372036854775808 ∧ _ then _ else 0) else _) = _
    rw [if_pos (by omega), if_neg (by omega)]
  · rw [if_neg e]
    show (if _ then _ else if _ then Vergo.Float.round F _ 1 else _) = _
    rw [if_neg (by omega), if_pos (by omega)]
    congr 1; omega

/-! ### math.Floor -/

theorem add_mags (a b : BitVec 64) (ha : a.msb = false) (hb : b.msb = false) :
    Vergo.Float64.add a b = BitVec.ofNat 64 (Vergo.Float.add F (mag a) (mag b)) := by
  have pa := parts a; have pb := parts b
  unfold signed at pa pb
  rw [ha] at pa; rw [hb] at pb
  unfold Vergo.Float64.add; rw [pa, pb]; rfl

/-- f - d is zero only for equal numbers. Any other result is not a NaN. -/
theorem sub_mag {f d : BitVec 64} (hf : f.msb = false) (hd : d.msb = false) (fin : mag f < 9218868437227405312)
    (le : size (mag d) ≤ size (mag f)) (fd : mag d < 9218868437227405312) :
    mag (Vergo.Float64.sub f d) ≤ 9218868437227405312 ∧
      (mag (Vergo.Float64.sub f d) = 0 ↔ size (mag f) = size (mag d)) := by
  have pf := parts f; have pn := parts (9223372036854775808 + d)
  unfold signed at pf pn
  rw [hf] at pf; rw [neg_msb, neg_mag, hd] at pn
  have e : Vergo.Float64.sub f d = BitVec.ofNat 64 (Vergo.Float.add F (mag f) (9223372036854775808 + mag d)) := by
    unfold Vergo.Float64.sub Vergo.Float64.neg Vergo.Float64.add
    rw [pf, pn, Nat.add_comm (mag d)]; rfl
  rw [e, add_other fin fd le]
  split
  · next h => exact ⟨by decide, fun _ => h, fun _ => rfl⟩
  · next h =>
    have a := round_le (size (mag f) - size (mag d))
    have b := round_pos (a := size (mag f) - size (mag d)) (by omega)
    rw [(of_nat (n := Vergo.Float.round F (size (mag f) - size (mag d)) 1) (by omega)).1]
    exact ⟨a, by omega, fun k => absurd k h⟩

/-- The next whole number is exact. -/
theorem add_one {d : BitVec 64} (hd : d.msb = false) (fin : mag d < 9218868437227405312) {k : Nat}
    (hk : size (mag d) = one * k) (lt : k < 4503599627370496) :
    (Vergo.Float64.add d 4607182418800017408).msb = false ∧
    mag (Vergo.Float64.add d 4607182418800017408) < 9218868437227405312 ∧
    size (mag (Vergo.Float64.add d 4607182418800017408)) = one * (k + 1) := by
  obtain ⟨n, hn, _, sn⟩ := whole_exists (k := k + 1) (by omega) (by omega)
  have s1 : size 4607182418800017408 = one := by
    rw [show (4607182418800017408 : Nat) = 4503599627370496 * 1023 + 0 by rfl, size_normal (by decide) (by decide)]
    unfold one; exact (pow_split (a := 52) (b := 1023 - 1) (by rfl)).symm
  have m1 : mag (4607182418800017408 : BitVec 64) = 4607182418800017408 := by decide
  have pos := one_pos
  have sum : size (mag d) + size 4607182418800017408 = size n := by rw [hk, s1, sn, Nat.mul_succ]
  rw [add_mags d _ hd (by decide), m1, add_same fin (by decide) (by omega), sum, round_size hn]
  have ⟨a, b⟩ := of_nat (n := n) (by omega)
  exact ⟨b, a.symm ▸ hn, a.symm ▸ sn⟩

/-- Go's math.floor, with math.Modf in its place. -/
def floor (w : Nat) (x : BitVec 64) : BitVec 64 :=
  if Vergo.Float64.eq x 0 then x
  else if ¬ Vergo.Float64.eq x x then x
  else if Vergo.Float64.lt 9218868437227405311 (x &&& (~~~9223372036854775808)) then x
  else if Vergo.Float64.lt x 0 then
    if ¬ Vergo.Float64.eq (copysign (Vergo.Float64.sub (Vergo.Float64.neg x) (trunc w (Vergo.Float64.neg x))) (Vergo.Float64.neg x)) 0
    then Vergo.Float64.neg (Vergo.Float64.add (trunc w (Vergo.Float64.neg x)) 4607182418800017408)
    else Vergo.Float64.neg (trunc w (Vergo.Float64.neg x))
  else trunc w x

theorem size_big {n : Nat} (h : one * 4503599627370496 ≤ size n) : drop n = n := by
  unfold drop
  by_cases a : n < 4841369599423283200
  · exfalso
    obtain ⟨m, hm, _, sm⟩ := whole_exists (k := 4503599627370496) (by decide) (by decide)
    by_cases c : n / 4503599627370496 ≤ 1
    · have := size_small (n := n) (by omega)
      have := one_pos
      omega
    · obtain ⟨q, r, hr, e⟩ : ∃ q r, r < 4503599627370496 ∧ n = 4503599627370496 * q + r :=
        ⟨n / 4503599627370496, n % 4503599627370496, Nat.mod_lt _ (by decide), by omega⟩
      subst e
      rw [size_normal (by omega) hr] at h
      have p : 2 ^ (q - 1) * 2 ≤ one := by
        unfold one; rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by unfold digits; omega)
      have := Nat.mul_lt_mul_of_pos_right (show 4503599627370496 + r < 2 * 4503599627370496 by omega) (Nat.two_pow_pos (q - 1))
      have := Nat.mul_le_mul_right 4503599627370496 p
      have e1 : 2 * 4503599627370496 * 2 ^ (q - 1) = 2 ^ (q - 1) * 2 * 4503599627370496 := by
        generalize 2 ^ (q - 1) = z; omega
      omega
  · rw [if_neg (by omega), if_neg a]

theorem mag_zero : mag (0 : BitVec 64) = 0 := by decide

theorem flip_msb (x : BitVec 64) : (Vergo.Float64.neg x).msb = !x.msb := neg_msb x
theorem flip_mag (x : BitVec 64) : mag (Vergo.Float64.neg x) = mag x := neg_mag x

theorem floor_rounds {w : Nat} (hw : w = 32 ∨ w = 64) (x : BitVec 64) :
    Rounds (fun v => v / one) x (floor w x) := by
  have lt := mag_lt x
  have pos := one_pos
  have zero : Vergo.Float64.eq x 0 ↔ mag x = 0 := by
    rw [eq_iff, mag_zero]; simp; cases x.msb <;> simp <;> omega
  have nan : Vergo.Float64.eq x x ↔ mag x ≤ 9218868437227405312 := by rw [eq_iff]; simp
  have inf : Vergo.Float64.lt 9218868437227405311 (x &&& (~~~9223372036854775808)) ↔ mag x = 9218868437227405312 := by
    generalize h : x &&& (~~~9223372036854775808) = y
    have ⟨a, b⟩ := abs_parts x y h
    rw [lt_iff, a, b, show mag (9218868437227405311 : BitVec 64) = 9218868437227405311 by decide,
      show (9218868437227405311 : BitVec 64).msb = false by decide]
    simp only [Bool.false_eq_true, if_false]; omega
  constructor
  · intro special
    have : ¬ mag x < 9218868437227405312 := special
    unfold floor
    rw [if_neg (by rw [zero]; omega)]
    by_cases c : mag x ≤ 9218868437227405312
    · rw [if_neg (by rw [nan]; omega), if_pos (by rw [inf]; omega)]
    · rw [if_pos (by rw [nan]; exact c)]
  · intro fin
    have fin : mag x < 9218868437227405312 := fin
    have neg : Vergo.Float64.lt x 0 ↔ x.msb = true ∧ 0 < mag x := by
      rw [lt_iff, mag_zero]; simp; cases x.msb <;> simp <;> omega
    unfold floor
    by_cases z : mag x = 0
    · rw [if_pos (zero.2 z)]
      refine ⟨fin, rfl, ?_⟩
      rw [value_eq, z, show size 0 = 0 from rfl]; simp
    rw [if_neg (by rw [zero]; exact z), if_neg (by rw [nan]; omega), if_neg (by rw [inf]; omega)]
    cases sx : x.msb
    · rw [if_neg (by rw [neg, sx]; simp)]
      have ⟨_, h⟩ := trunc_rounds hw x
      obtain ⟨a, b, c⟩ := h fin
      refine ⟨a, b.trans sx, c.trans ?_⟩
      rw [value_eq, sx]; simp only [Bool.false_eq_true, if_false]
      rw [tdiv_size]; rfl
    · rw [if_pos (by rw [neg]; exact ⟨sx, by omega⟩)]
      have ns : (Vergo.Float64.neg x).msb = false := by rw [flip_msb, sx]; rfl
      have nm : mag (Vergo.Float64.neg x) = mag x := neg_mag x
      have ⟨ts, tm⟩ := trunc_parts hw (Vergo.Float64.neg x)
      rw [ns] at ts; rw [nm] at tm
      have sd := size_drop (mag x)
      have le : size (drop (mag x)) ≤ size (mag x) := by rw [sd]; exact Nat.mul_div_le ..
      have fd := Nat.lt_of_le_of_lt (drop_le (mag x)) fin
      have ⟨sub1, sub2⟩ := sub_mag ns ts (nm.symm ▸ fin) (by rw [tm, nm]; exact le) (tm.symm ▸ fd)
      rw [nm, tm] at sub2
      have test : Vergo.Float64.eq (copysign (Vergo.Float64.sub (Vergo.Float64.neg x) (trunc w (Vergo.Float64.neg x))) (Vergo.Float64.neg x)) 0
          ↔ size (mag x) = size (drop (mag x)) := by
        rw [eq_iff, copysign_mag, copysign_msb, ns, mag_zero, ← sub2]; simp; omega
      have vx : value x = -(size (mag x) : Int) := by rw [value_eq, sx]; rfl
      by_cases whole : size (mag x) = size (drop (mag x))
      · rw [if_neg (by rw [test]; exact fun h => h whole)]
        refine ⟨?_, ?_, ?_⟩
        · show mag (Vergo.Float64.neg _) < _; rw [flip_mag, tm]; exact fd
        · rw [flip_msb, ts]; rfl
        · rw [value_eq, flip_msb, flip_mag, ts, tm, vx]
          simp only [Bool.not_false, if_true]
          generalize size (mag x) / one = k at sd
          rw [whole.trans sd, sd, Int.natCast_mul, ← Int.mul_neg, Int.mul_ediv_cancel_left _ (by omega)]
      · rw [if_pos (by rw [test]; exact whole)]
        have small : size (mag x) / one < 4503599627370496 := by
          rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm]
          by_cases c : size (mag x) < one * 4503599627370496
          · exact c
          · exact absurd (congrArg size (size_big (by omega))).symm whole
        have ⟨as, am, av⟩ := add_one ts (tm.symm ▸ fd) (by rw [tm]; exact sd) small
        generalize Vergo.Float64.add (trunc w (Vergo.Float64.neg x)) 4607182418800017408 = r at as am av
        refine ⟨?_, ?_, ?_⟩
        · show mag (Vergo.Float64.neg _) < _; rw [flip_mag]; exact am
        · rw [flip_msb, as]; rfl
        · rw [value_eq, flip_msb, flip_mag, as, av, vx]
          simp only [Bool.not_false, if_true]
          have dm := Nat.div_add_mod (size (mag x)) one
          have ml := Nat.mod_lt (size (mag x)) pos
          rw [sd] at whole
          generalize size (mag x) / one = k at *
          generalize size (mag x) % one = r at *
          rw [Int.natCast_mul, ← Int.mul_neg]
          congr 1
          symm
          rw [Int.ediv_eq_iff_of_pos (by omega)]
          rw [← dm]
          push_cast
          rw [Int.neg_mul, Int.add_mul, Int.mul_comm (k : Int)]
          constructor <;> omega

/-- Vergo's model of Go's floor computes `floor`, whatever modf is, if modf splits
    off the whole part. -/
theorem model_floor {w : Nat} {modf : BitVec 64 → Vergo.Outcome (BitVec 64 × BitVec 64)}
    (h : ∀ x, modf x = .done (trunc w x, copysign (Vergo.Float64.sub x (trunc w x)) x)) (x : BitVec 64) :
    (if Vergo.Float64.eq x 0 then .done x
      else if decide (¬ Vergo.Float64.eq x x) = true then .done x
      else if decide (Vergo.Float64.lt 9218868437227405311 (x &&& (~~~9223372036854775808))) = true then .done x
      else if Vergo.Float64.lt x 0 then
        Vergo.Outcome.bind (modf (Vergo.Float64.neg x)) fun p =>
          if ¬ Vergo.Float64.eq p.2 0
          then .done (Vergo.Float64.neg (Vergo.Float64.add p.1 4607182418800017408))
          else .done (Vergo.Float64.neg p.1)
      else Vergo.Outcome.bind (modf x) fun p => .done p.1) = Vergo.Outcome.done (floor w x) := by
  rw [h, h]
  simp only [floor, Vergo.Outcome.bind, decide_eq_true_eq]
  repeat' split
  all_goals first | rfl | contradiction

/-- Go computes math.Ceil from math.Floor. -/
theorem ceil_rounds {w : Nat} (hw : w = 32 ∨ w = 64) (x : BitVec 64) :
    Rounds (fun v => -(-v / one)) x (Vergo.Float64.neg (floor w (Vergo.Float64.neg x))) := by
  have ⟨special, whole⟩ := floor_rounds hw (Vergo.Float64.neg x)
  have f : Finite (Vergo.Float64.neg x) ↔ Finite x := by
    show mag _ < _ ↔ mag _ < _; rw [flip_mag]
  have v : ∀ y, value (Vergo.Float64.neg y) = -value y := by
    intro y; rw [value_eq, value_eq, flip_msb, flip_mag]; cases y.msb <;> simp
  constructor
  · intro h
    rw [special (fun k => h (f.1 k))]
    exact ext (by rw [flip_msb, flip_msb, Bool.not_not]) (by rw [flip_mag, flip_mag])
  · intro h
    obtain ⟨a, b, c⟩ := whole (f.2 h)
    refine ⟨?_, ?_, ?_⟩
    · show mag (Vergo.Float64.neg _) < _; rw [flip_mag]; exact a
    · rw [flip_msb, b, flip_msb, Bool.not_not]
    · rw [v, c, v, Int.mul_neg]

end FloatStep
