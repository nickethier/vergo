import RuleText
import RuleSplit

/- What strings.Repeat returns.

   Go returns early for a count of 0 or 1 and for an empty string. It panics for
   a negative count, and if an int cannot hold the length of the result. For a
   few common strings it takes a part of a constant. Otherwise it writes the
   string once, and then again and again a part of what it has written so far.
   The result is `repeats`. This is proved here once, for a copy of the function
   as Vergo models it. A proof of a rule has to show that Go does not panic. -/
namespace RuleRepeat
open Lean Meta Elab Tactic RuleArithmetic RuleText

/-- `n` copies of `s`. -/
def copies (s : Text) (n : Nat) : Text := (List.replicate n s).flatten

/-- What `strings.Repeat(s, n)` returns. -/
def repeats (s : Text) (n : Int) : Text := copies s n.toNat

/-- strings.Repeat does not panic. -/
def Fits (s : Text) (n : Int) : Prop :=
  0 ≤ n ∧ n ≤ 9223372036854775807 ∧ (s.length : Int) * n ≤ 9223372036854775807

theorem copies_succ (s : Text) (n : Nat) : copies s (n + 1) = s ++ copies s n := by simp [copies, List.replicate_succ]
theorem copies_one (s : Text) : copies s 1 = s := by simp [copies]
theorem copies_add (s : Text) (m n : Nat) : copies s (m + n) = copies s m ++ copies s n := by
  simp [copies, ← List.replicate_append_replicate]
theorem copies_length (s : Text) (n : Nat) : (copies s n).length = s.length * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies_succ, List.length_append, ih, Nat.mul_succ, Nat.add_comm]
theorem copies_empty (n : Nat) : copies [] n = [] := by simp [copies]
/-- A part of the copies that ends with one of them. -/
theorem copies_take (s : Text) (m n : Nat) (h : m ≤ n) : (copies s n).take (s.length * m) = copies s m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
  rw [copies_add, ← copies_length, List.take_left]
/-- Copies of a text that has only the byte `c`. -/
theorem copies_byte (c : BitVec 8) (k n : Nat) : copies (List.replicate k c) n = List.replicate (k * n) c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies_succ, ih, List.replicate_append_replicate, Nat.mul_succ, Nat.add_comm]

theorem wrap (x : Int) (h : -9223372036854775808 ≤ x ∧ x < 9223372036854775808) : (BitVec.ofInt 64 x).toInt = x := RuleSplit.wrap x h

/-! ### The size of the result

Go multiplies the length and the count with bits.Mul, which returns the upper and
the lower half of the product. -/

theorem mul_high (x y : BitVec 64) (h : x.toNat * y.toNat < 18446744073709551616) :
    (((((x : BitVec 64) >>> (32 : Nat)) * ((y : BitVec 64) >>> (32 : Nat))) + ((((((x : BitVec 64) >>> (32 : Nat)) * (y &&& 4294967295)) +
      ((((x &&& 4294967295) * (y &&& 4294967295)) : BitVec 64) >>> (32 : Nat))) : BitVec 64) >>> (32 : Nat))) + ((((((((x : BitVec 64) >>> (32 : Nat)) *
      (y &&& 4294967295)) + ((((x &&& 4294967295) * (y &&& 4294967295)) : BitVec 64) >>> (32 : Nat))) &&& 4294967295) + ((x &&& 4294967295) *
      ((y : BitVec 64) >>> (32 : Nat)))) : BitVec 64) >>> (32 : Nat))) = 0 := by
  have low (z : BitVec 64) : (z &&& 4294967295).toNat = z.toNat % 4294967296 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod z.toNat 32
  apply BitVec.eq_of_toNat_eq
  show _ = 0
  have hx := x.isLt
  have hy := y.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ushiftRight, low, Nat.shiftRight_eq_div_pow, Nat.reducePow] at *
  generalize x.toNat = x at *
  generalize y.toNat = y at *
  have ex : x = 4294967296 * (x / 4294967296) + x % 4294967296 := (Nat.div_add_mod ..).symm
  have ey : y = 4294967296 * (y / 4294967296) + y % 4294967296 := (Nat.div_add_mod ..).symm
  have x1 : x / 4294967296 < 4294967296 := by omega
  have x0 : x % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  have y1 : y / 4294967296 < 4294967296 := by omega
  have y0 : y % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  rw [ex, ey] at h
  generalize x / 4294967296 = a at *
  generalize x % 4294967296 = b at *
  generalize y / 4294967296 = c at *
  generalize y % 4294967296 = d at *
  have e : (4294967296 * a + b) * (4294967296 * c + d) = 18446744073709551616 * (a * c) + 4294967296 * (a * d + b * c) + b * d := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm _ 4294967296]; omega
  rw [e] at h
  generalize a * c = p at *
  generalize a * d = q at *
  generalize b * c = r at *
  generalize b * d = t at *
  omega

theorem mul_small {s : Text} {n : Int} (positive : 0 ≤ n) (h : (s.length : Int) * n < 18446744073709551616) :
    (BitVec.ofInt 64 s.length).toNat * (BitVec.ofInt 64 n).toNat < 18446744073709551616 := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le positive
  rw [← Int.natCast_mul] at h
  rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.mod_le ..) (Nat.mod_le ..)) (by omega)

/-! ### The switch for common strings -/

/-- How strings.HasPrefix compares the start of a text. -/
theorem starts {R : Type} (done : Bool → R) (panic : R) (text s : Text) :
    (if (text.length : Int) ≥ (s.length : Int) then (if 0 ≤ 0 ∧ 0 ≤ (s.length : Int) ∧ (s.length : Int) ≤ (text.length : Int) then
      done (decide (((text.take (Int.toNat (s.length : Int))).drop (Int.toNat 0)) = s)) else panic) else done false) =
    done (decide (text.take s.length = s)) := by
  by_cases h : (text.length : Int) ≥ (s.length : Int)
  · rw [if_pos h, if_pos (by omega)]; rfl
  · rw [if_neg h]; congr 1; symm
    rw [decide_eq_false_iff_not]
    intro e
    have := congrArg List.length e
    rw [List.length_take] at this; omega


/-- The switch returns the copies of `s`, or says that it does not know them. -/
def Good {R : Type} (done : Text × Bool → R) (s : Text) (size : Int) (r : R) : Prop :=
  ∃ t b, r = done (t, b) ∧ (b = true → ∃ c, s = List.replicate s.length c ∧ t = List.replicate size.toNat c)

section
variable {R : Type} {done : Text × Bool → R} {s : Text} {size : Int}

theorem good_none (t : Text) : Good done s size (done (t, false)) := ⟨t, false, rfl, by simp⟩
theorem good_bind {O : Type} {bind : O → (Bool → R) → R} {k : Bool → R} {x y : O} (e : x = y) (h : Good done s size (bind y k)) :
    Good done s size (bind x k) := e ▸ h
theorem good_ite {c : Prop} [Decidable c] {a b : R} (yes : c → Good done s size a) (no : ¬ c → Good done s size b) :
    Good done s size (if c then a else b) := of_ite _ yes no
/-- One case: the constant is `k` times `c`. -/
theorem good_text {text : Text} {panic no : R} (c : BitVec 8) (k : Nat) (e : text = List.replicate k c) (low : 0 ≤ size) (high : size ≤ k)
    (rest : Good done s size no) :
    Good done s size (if decide (text.take s.length = s) = true then
      (if 0 ≤ 0 ∧ 0 ≤ size ∧ size ≤ (text.length : Int) then done ((text.take (Int.toNat size)).drop (Int.toNat 0), true) else panic) else no) := by
  subst e
  refine of_ite _ (fun h => ?_) (fun _ => rest)
  rw [if_pos (by rw [List.length_replicate]; omega)]
  refine ⟨_, _, rfl, fun _ => ⟨c, ?_, ?_⟩⟩
  · have h := of_decide_eq_true h
    rw [List.take_replicate] at h
    have := congrArg List.length h
    rw [List.length_replicate] at this
    rw [this] at h; exact h.symm
  · rw [List.take_replicate, Int.toNat_zero, List.drop_zero, Nat.min_eq_left (by omega)]
/-- The switch around it asks for the first byte. -/
theorem good_known {t : Text} {b : Bool} (h : b = true → ∃ c, s = List.replicate s.length c ∧ t = List.replicate size.toNat c) :
    Good done s size (if b = true then done (t, true) else done ([], false)) := by
  cases b
  · exact good_none _
  · exact ⟨t, true, rfl, h⟩

theorem good_copies {t : Text} {n : Int} (positive : 0 ≤ n) (h : ∃ c, s = List.replicate s.length c ∧ t = List.replicate ((s.length : Int) * n).toNat c) :
    t = repeats s n := by
  obtain ⟨c, hs, ht⟩ := h
  rw [ht, repeats]
  conv => rhs; rw [hs]
  rw [copies_byte]; congr 1
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le positive
  rw [← Int.natCast_mul]; rfl
end

/-! ### The function, as Vergo models it -/

section
variable {S : Type} (next : Text → Int → Int → S) (done : Text → S) (panic : S)

/-- One pass of the loop. -/
def goStep (s0 : Text) (s1 s2 : Int) : S :=
  (if (s0.length : Int) < s1 then (if 0 ≤ 0 ∧ 0 ≤ (min (min (BitVec.ofInt 64 (s1 - (s0.length : Int))).toInt (s0.length : Int)) s2) ∧ (min (min
    (BitVec.ofInt 64 (s1 - (s0.length : Int))).toInt (s0.length : Int)) s2) ≤ (s0.length : Int) then (next (s0 ++ ((s0.take (Int.toNat (min (min
    (BitVec.ofInt 64 (s1 - (s0.length : Int))).toInt (s0.length : Int)) s2))).drop (Int.toNat 0))) s1 s2) else panic) else (done s0))

/-- What Go does before it. `product` has the two halves of the size, and `known`
is the switch. -/
def goStart (product : BitVec 64 × BitVec 64) (known : Text → Int → (Text × Bool → S) → S) (s_ : Text) (count : Int) : S :=
  (if count = 0 then (done ([] : List (BitVec 8))) else (if count = 1 then (done s_) else (if count < 0 then panic else (if product.1 > 0 then panic
    else (if product.2 > 9223372036854775807 then panic else (if (s_.length : Int) = 0 then (done ([] : List (BitVec 8))) else (known s_ (BitVec.ofNat
    64 product.2.toNat).toInt (fun bound0 => (if bound0.2 then (done bound0.1) else (if (BitVec.ofNat 64 product.2.toNat).toInt > 8192 then (if
    (s_.length : Int) ≠ 0 then (if (BitVec.ofInt 64 ((BitVec.ofInt 64 (Int.tdiv 8192 (s_.length : Int))).toInt * (s_.length : Int))).toInt = 0 then
    (if (BitVec.ofNat 64 product.2.toNat).toInt < 0 then panic else (next (([] : List (BitVec 8)) ++ s_) (BitVec.ofNat 64 product.2.toNat).toInt
    (s_.length : Int))) else (if (BitVec.ofNat 64 product.2.toNat).toInt < 0 then panic else (next (([] : List (BitVec 8)) ++ s_) (BitVec.ofNat 64
    product.2.toNat).toInt (BitVec.ofInt 64 ((BitVec.ofInt 64 (Int.tdiv 8192 (s_.length : Int))).toInt * (s_.length : Int))).toInt))) else panic) else
    (if (BitVec.ofNat 64 product.2.toNat).toInt < 0 then panic else (next (([] : List (BitVec 8)) ++ s_) (BitVec.ofNat 64 product.2.toNat).toInt
    (BitVec.ofNat 64 product.2.toNat).toInt))))))))))))

variable {s : Text} {run : Nat → Text → Int → Int → S}
  (goes : ∀ f s0 s1 s2 t0 t1 t2, goStep next done panic s0 s1 s2 = next t0 t1 t2 → run (f + 1) s0 s1 s2 = run f t0 t1 t2)
  (ends : ∀ f s0 s1 s2 r, goStep next done panic s0 s1 s2 = done r → run (f + 1) s0 s1 s2 = done r)
include goes ends

/-- The loop has written `j` of `n` copies, and writes at most `q` in a pass. -/
theorem loop (n q : Nat) (size : s.length * n ≤ 9223372036854775807) (some : 0 < q) (long : 0 < s.length) (k j : Nat) (left : n ≤ j + k) (hj : 0 < j)
    (most : j ≤ n) (f : Nat) (hf : k < f) :
    run f (copies s j) ((s.length * n : Nat) : Int) ((s.length * q : Nat) : Int) = done (copies s n) := by
  induction k generalizing j f with
  | zero =>
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain rfl : j = n := by omega
    exact ends _ _ _ _ _ (by rw [goStep, copies_length, if_neg (by omega)])
  | succ k ih =>
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rcases Nat.lt_or_ge j n with h | h
    · have e : min (min ((s.length * n : Nat) - (s.length * j : Nat) : Int) (s.length * j : Nat)) (s.length * q : Nat) =
          ((s.length * min (min (n - j) j) q : Nat) : Int) := by
        rw [← Nat.mul_min_mul_left, ← Nat.mul_min_mul_left, Nat.mul_sub]
        have := Nat.mul_le_mul_left s.length most
        omega
      have a := Nat.mul_le_mul_left s.length (show min (min (n - j) j) q ≤ j by omega)
      have b := Nat.mul_lt_mul_of_pos_left h long
      refine (goes _ _ _ _ (copies s (j + min (min (n - j) j) q)) (s.length * n : Nat) (s.length * q : Nat) ?_).trans
        (ih _ (by omega) (by omega) (by omega) f (by omega))
      rw [goStep, copies_length, if_pos (by omega), wrap _ (by omega), e, if_pos (by omega), Int.toNat_natCast, Int.toNat_zero, List.drop_zero,
        copies_take _ _ _ (by omega), copies_add]
    · obtain rfl : j = n := by omega
      exact ends _ _ _ _ _ (by rw [goStep, copies_length, if_neg (by omega)])

omit goes ends in
theorem start {n : Int} (fits : Fits s n) {product : BitVec 64 × BitVec 64} (high : (s.length : Int) * n < 18446744073709551616 → product.1 = 0)
    (low : product.2 = BitVec.ofInt 64 s.length * BitVec.ofInt 64 n) {known : Text → Int → (Text × Bool → S) → S}
    (knows : ∀ size : Int, 0 ≤ size → 0 < s.length → ∃ t b, (∀ k, known s size k = k (t, b)) ∧
      (b = true → ∃ c, s = List.replicate s.length c ∧ t = List.replicate size.toNat c)) :
    goStart next done panic product known s n = done (repeats s n) ∨ (0 < s.length ∧ 1 < n ∧ ∃ q : Nat, 0 < q ∧
      goStart next done panic product known s n = next s ((s.length * n.toNat : Nat) : Int) ((s.length * q : Nat) : Int)) := by
  obtain ⟨positive, most, limit⟩ := fits
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le positive
  rw [← Int.natCast_mul] at limit high
  have size : product.2 = BitVec.ofNat 64 (s.length * n) := by
    rw [low]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mul_mod_mod, Nat.mod_mul_mod]
  have nat : product.2.toNat = s.length * n := by rw [size, BitVec.toNat_ofNat]; omega
  have int : (BitVec.ofNat 64 (s.length * n)).toInt = ((s.length * n : Nat) : Int) := by
    rw [← BitVec.ofInt_natCast, wrap _ (by omega)]
  rw [goStart]
  by_cases n0 : n = 0
  · subst n0; exact .inl rfl
  rw [if_neg (by omega)]
  by_cases n1 : n = 1
  · subst n1; left; rw [if_pos (by rfl)]; exact congrArg done (copies_one s).symm
  rw [if_neg (by omega), if_neg (by omega), if_neg (by rw [high (by omega)]; decide),
    if_neg (by rw [gt_iff_lt, BitVec.lt_def, nat]; show ¬ 9223372036854775807 < _; omega)]
  rcases Nat.eq_zero_or_pos s.length with s0 | long
  · left; rw [if_pos (by omega), List.eq_nil_of_length_eq_zero s0]; exact congrArg done (copies_empty _).symm
  rw [if_neg (by omega), nat, int]
  obtain ⟨t, b, e, h⟩ := knows (s.length * n : Nat) (by omega) long
  rw [e]
  cases b with
  | true =>
    left
    rw [if_pos rfl]
    exact congrArg done (good_copies positive (by rw [← Int.natCast_mul]; exact h rfl))
  | false =>
    right
    refine ⟨long, by omega, ?_⟩
    rw [if_neg Bool.false_ne_true, Int.toNat_natCast]
    by_cases large : ((s.length * n : Nat) : Int) > 8192
    · have d : Int.tdiv 8192 (s.length : Int) = ((8192 / s.length : Nat) : Int) := rfl
      have d1 : 8192 / s.length ≤ 8192 := Nat.div_le_self ..
      have d2 : 8192 / s.length * s.length ≤ 8192 := Nat.div_mul_le_self ..
      rw [if_pos large, if_pos (by omega), d]
      clear d
      generalize 8192 / s.length = q at *
      rw [wrap q (by omega), ← Int.natCast_mul, wrap _ (by omega)]
      by_cases none : q = 0
      · refine ⟨1, by omega, ?_⟩
        rw [if_pos (by rw [none, Nat.zero_mul]; rfl), if_neg (by omega), List.nil_append, Nat.mul_one]
      · refine ⟨q, by omega, ?_⟩
        have := Nat.mul_pos (Nat.pos_of_ne_zero none) long
        rw [if_neg (by omega), if_neg (by omega), List.nil_append, Nat.mul_comm q]
    · refine ⟨n, by omega, ?_⟩
      rw [if_neg large, if_neg (by omega), List.nil_append]

/-- Go's strings.Repeat returns `repeats`. -/
theorem repeated {n : Int} (fits : Fits s n) {product : BitVec 64 × BitVec 64} (high : (s.length : Int) * n < 18446744073709551616 → product.1 = 0)
    (low : product.2 = BitVec.ofInt 64 s.length * BitVec.ofInt 64 n) {known : Text → Int → (Text × Bool → S) → S}
    (knows : ∀ size : Int, 0 ≤ size → 0 < s.length → ∃ t b, (∀ k, known s size k = k (t, b)) ∧
      (b = true → ∃ c, s = List.replicate s.length c ∧ t = List.replicate size.toNat c)) (whole : Nat → S)
    (h1 : ∀ f r, goStart next done panic product known s n = done r → whole f = done r)
    (h2 : ∀ f t0 t1 t2, goStart next done panic product known s n = next t0 t1 t2 → whole f = run f t0 t1 t2)
    (f : Nat) (hf : n.toNat + 1 ≤ f) : whole f = done (repeats s n) := by
  rcases start next done panic fits high low knows with e | ⟨long, more, q, some, e⟩
  · exact h1 _ _ e
  · rw [h2 _ _ _ _ e]
    have ⟨_, _, limit⟩ := fits
    have size : s.length * n.toNat ≤ 9223372036854775807 := by
      have : ((s.length * n.toNat : Nat) : Int) = s.length * n := by rw [Int.natCast_mul, Int.toNat_of_nonneg fits.1]
      omega
    have := loop next done panic goes ends n.toNat q size some long (n.toNat - 1) 1 (by omega) (by omega) (by omega) f (by omega)
    rwa [copies_one] at this
end

/-! ### Rules about the result -/

theorem repeats_zero (s : Text) : repeats s 0 = [] := rfl
theorem repeats_one (s : Text) : repeats s 1 = s := copies_one s
theorem repeats_two (s : Text) : repeats s 2 = s ++ s := by
  show copies s 2 = _
  rw [copies_succ, copies_one]
theorem repeats_three (s : Text) : repeats s 3 = s ++ s ++ s := by
  show copies s 3 = _
  rw [copies_succ, copies_succ, copies_one, List.append_assoc]
/-- One copy more. -/
theorem repeats_next (s : Text) {n : Int} (h : 0 ≤ n) : repeats s (1 + n) = s ++ repeats s n := by
  rw [repeats, show (1 + n).toNat = n.toNat + 1 by omega]; exact copies_succ ..
theorem repeats_next' (s : Text) {n : Int} (h : 0 ≤ n) : repeats s (n + 1) = s ++ repeats s n := by rw [Int.add_comm, repeats_next s h]
theorem repeats_empty (n : Int) : repeats [] n = [] := copies_empty _

theorem repeats_length (s : Text) {n : Int} (h : 0 ≤ n) : ((repeats s n).length : Int) = s.length * n := by
  rw [repeats, copies_length, Int.natCast_mul, Int.toNat_of_nonneg h]
theorem size_most {s : Text} {n a b : Int} (low : 0 ≤ n) (ha : (s.length : Int) ≤ a) (hb : n ≤ b) :
    0 ≤ (s.length : Int) * n ∧ (s.length : Int) * n ≤ a * b :=
  ⟨Int.mul_nonneg (by omega) low, Int.mul_le_mul ha hb low (by omega)⟩
theorem size_least (s : Text) {n : Int} (h : 1 ≤ n) : (s.length : Int) ≤ s.length * n := by
  have := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg s.length)
  rwa [Int.mul_one] at this
theorem fits_few {s : Text} {n a b : Int} (low : 0 ≤ n) (ha : (s.length : Int) ≤ a) (hb : n ≤ b)
    (limit : b ≤ 9223372036854775807 ∧ a * b ≤ 9223372036854775807) : Fits s n :=
  ⟨low, by omega, Int.le_trans (size_most low ha hb).2 limit.2⟩

theorem fits_none {s : Text} {n : Int} (h : n = 0) : Fits s n := by subst h; exact ⟨by decide, by decide, by simp⟩
theorem fits_once {s : Text} {n : Int} (h : n = 1) (most : (s.length : Int) ≤ 9223372036854775807) : Fits s n := by
  subst h; exact ⟨by decide, by decide, by rwa [Int.mul_one]⟩

theorem mem_repeats (c : BitVec 8) (s : Text) (n : Int) : c ∈ repeats s n ↔ 0 < n ∧ c ∈ s := by
  simp only [repeats, copies, List.mem_flatten, List.mem_replicate]
  constructor
  · rintro ⟨_, ⟨h, rfl⟩, m⟩; exact ⟨by omega, m⟩
  · rintro ⟨h, m⟩; exact ⟨s, ⟨by omega, rfl⟩, m⟩

/-- Every byte of the result is one of the text. -/
theorem repeats_all {s : Text} {P : Nat → Prop} (all : ∀ b ∈ s, P b.toNat) (n : Int) (i : Nat) :
    i < (repeats s n).length → P (((repeats s n)[i]?).getD 0).toNat := by
  intro h
  rw [List.getElem?_eq_getElem h, Option.getD_some]
  exact all _ ((mem_repeats _ _ _).mp (List.getElem_mem h)).2
theorem copies_at (s : Text) (n i : Nat) (h : i < s.length * n) : (copies s n)[i]? = s[i % s.length]? := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [copies_succ, List.getElem?_append]
    split
    · rw [Nat.mod_eq_of_lt (by assumption)]
    · rw [ih _ (by rw [Nat.mul_succ] at h; omega), ← Nat.mod_eq_sub_mod (by omega)]
theorem repeats_at (s : Text) (n : Int) (i : Nat) : i < (repeats s n).length →
    i % s.length < s.length ∧ ((s[i % s.length]?).getD 0).toNat = (((repeats s n)[i]?).getD 0).toNat := by
  intro h
  rw [repeats, copies_length] at h
  refine ⟨Nat.mod_lt _ (Nat.pos_of_ne_zero fun e => by rw [e] at h; omega), ?_⟩
  rw [repeats, copies_at _ _ _ h]
theorem repeats_tmod {s : Text} {n i : Int} (low : 0 ≤ i) (high : i < (repeats s n).length) (some : (s.length : Int) ≤ 9223372036854775807) :
    ((repeats s n)[i.toNat]?).getD 0 = (s[(BitVec.ofInt 64 (i.tmod (s.length : Int))).toInt.toNat]?).getD 0 := by
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le low
  have ⟨h, e⟩ := repeats_at s n i (by omega)
  rw [show (i : Int).tmod (s.length : Int) = ((i % s.length : Nat) : Int) from rfl]
  generalize i % s.length = j at *
  rw [wrap j (by omega), Int.toNat_natCast, Int.toNat_natCast]
  exact (BitVec.eq_of_toNat_eq e).symm

/-- What a result of at least one copy starts and ends with. -/
theorem repeats_ends (s : Text) {n : Int} (h : 0 < n) : (∃ t, repeats s n = s ++ t) ∧ ∃ t, repeats s n = t ++ s := by
  obtain ⟨k, e⟩ : ∃ k, n.toNat = k + 1 := ⟨n.toNat - 1, by omega⟩
  rw [repeats, e]
  exact ⟨⟨_, copies_succ s k⟩, ⟨_, by rw [copies_add, copies_one]⟩⟩
theorem last_part (t x : Text) (n : Nat) (h : n = t.length) : (t ++ x).drop n = x := by rw [h, List.drop_left]

/-- Numbers that can be a limit for a length or a count. An int can hold the
product of any two of them that are not above the last one here. -/
def limits : TacticM (Array Int) := do
  let numbers := (← allTerms).filterMap number? |>.filter fun n => 0 ≤ n && n < 4611686018427387904
  return ((numbers.push 2147483648).foldl (fun ns n => if ns.contains n then ns else ns.push n) #[]).qsort (· < ·)

/-- Add what is known about each result. -/
elab "repeat_facts" : tactic => do
  evalTactic (← `(tactic| try simp only [repeats_zero, repeats_one, repeats_two, repeats_three, repeats_empty, List.length_append, List.length_nil] at *))
  let all ← allTerms
  let numbers ← limits
  let mut found := false
  for e in all do
    let (``repeats, #[s, n]) := e.getAppFnArgs | continue
    if e.hasLooseBVars then continue
    found := true
    let fixed := s.listLit?.map (·.2)
    let size ← withMainContext do mkAppM ``List.length #[s]
    -- The length of a constant is a number.
    let sized (proof : Expr) : MetaM Expr := do
      let some bytes := fixed | return proof
      mkExpectedTypeHint proof ((← inferType proof).replace fun x => if x == size then some (toExpr bytes.length) else none)
    if let some low ← linear? (← withMainContext <| mkAppM ``LE.le #[toExpr (0 : Int), n]) then
      learn (do sized (mkApp3 (mkConst ``repeats_length) s n low))
      if fixed.isNone then
        let size ← withMainContext do mkAppOptM ``Nat.cast #[mkConst ``Int, none, size]
        learn (mkAppM ``Int.mul_comm #[n, size])
        if let some one ← linear? (← withMainContext <| mkAppM ``LE.le #[toExpr (1 : Int), n]) then learn (return mkApp3 (mkConst ``size_least) s n one)
        if let (some a, some b) := (← bound? true size numbers, ← bound? true n numbers) then learn (mkAppM ``size_most #[low, a, b])
    for x in all do
      let (``Option.getD, #[_, get, _]) := x.getAppFnArgs | continue
      let (``GetElem?.getElem?, #[_, _, _, _, _, l, i]) := get.getAppFnArgs | continue
      unless l == e && !i.hasLooseBVars do continue
      let values ← withMainContext do (fixed.getD []).filterMapM fun b => return (← getBitVecValue? b).map (·.2.toNat)
      if fixed.any (·.length == values.length) && values.length ≤ 8 then
        learn do
          let numbers ← withLocalDeclD `n (mkConst ``Nat) fun n => do
            let each ← values.eraseDups.mapM fun v => mkEq n (toExpr v)
            mkLambdaFVars #[n] (match each.reverse with | [] => mkConst ``False | last :: rest => rest.foldl (fun p q => mkOr q p) last)
          let source := mkApp2 (mkConst ``repeats_all) s numbers
          let all ← mkDecideProof (← Core.betaReduce (← inferType source).bindingDomain!)
          let proof := mkAppN source #[all, n, i]
          mkExpectedTypeHint proof (← Core.betaReduce (← inferType proof))
      else learn (return mkApp3 (mkConst ``repeats_at) s n i)
  unless found do throwError "no result"

/-- Prove that Go does not panic. -/
elab "repeat_fits" : tactic => do
  let (``Fits, #[s, n]) := (← instantiateMVars (← getMainTarget)).getAppFnArgs | throwError "another goal"
  try
    evalTactic (← `(tactic| first
    | exact fits_none (by omega)
    | exact fits_once (by omega) (by omega)
    | (
      refine ⟨?_, ?_, ?_⟩ <;> (try simp only [List.length_cons, List.length_nil]) <;> (try simp (discharger := omega) only [wrap]) <;> omega)))
    return
  catch _ => pure ()
  evalTactic (← `(tactic| try simp (discharger := omega) only [wrap] at *))
  let (``Fits, #[s, n]) := (← instantiateMVars (← getMainTarget)).getAppFnArgs | throwError "another goal {s} {n}"
  let numbers ← limits
  let size ← withMainContext do mkAppOptM ``Nat.cast #[mkConst ``Int, none, ← mkAppM ``List.length #[s]]
  let (some a, some b) := (← bound? true size numbers, ← bound? true n numbers) | throwError "no limit"
  let (a, b) ← withMainContext do return (← Term.exprToSyntax a, ← Term.exprToSyntax b)
  evalTactic (← `(tactic| exact fits_few (by omega) $a $b (by decide)))

/-- Prove a goal about the bytes of a result or about how it starts or ends. -/
elab "repeat_rule" : tactic => do
  -- What the rule asks can make a count a constant.
  for e in ← allTerms do
    let (``repeats, #[s, n]) := e.getAppFnArgs | continue
    if e.hasLooseBVars || (number? n).isSome then continue
    for k in [0, 1, 2, 3] do
      if (← linear? (← withMainContext <| mkEq n (toExpr (Int.ofNat k)))).isSome then
        let (s, n) ← withMainContext do return (← Term.exprToSyntax s, ← Term.exprToSyntax n)
        evalTactic (← `(tactic| (
          have same : repeats $s $n = repeats $s $(quote k) := congrArg _ (by omega)
          simp only [same] at *)))
        break
  evalTactic (← `(tactic| try simp only [repeats_zero, repeats_one, repeats_two, repeats_three, repeats_empty] at *))
  evalTactic (← `(tactic| try simp (discharger := omega) only [wrap, repeats_next, repeats_next'] at *))
  evalTactic (← `(tactic| try simp only [RuleSplit.index_self, RuleSplit.index_found, RuleSplit.index_missing, RuleSplit.index_is_missing,
    mem_repeats, List.mem_append, ge_iff_le, gt_iff_lt, ne_eq, Classical.not_not, Bool.not_eq_true', Bool.not_eq_false', decide_eq_true_eq,
    decide_eq_false_iff_not, Bool.not_eq_true, Bool.not_eq_false] at *))
  if (← getUnsolvedGoals).isEmpty then return
  let saved ← saveState
  try
    evalTactic (← `(tactic| first
      | done
      | (simp_all; done)
      | (simp_all; omega)
      | grind))
    return
  catch _ => saved.restore
  try
    evalTactic (← `(tactic| (
      (try simp only [List.length_append] at *)
      first
      | (repeat_facts; (try simp (discharger := omega) only [wrap] at *); omega)
      | (exfalso; repeat_facts; omega))))
    return
  catch _ => saved.restore
  try
    evalTactic (← `(tactic| (
      -- The byte is in the result or in a text before or after it.
      refine BitVec.eq_of_toNat_eq ?_
      simp only [List.getElem?_append, List.length_append] at *
      repeat' split
      all_goals (try repeat_facts)
      all_goals (try simp only [BitVec.reduceToNat] at *)
      all_goals first | omega | (rename_i seen; exact seen (by omega)))))
    return
  catch _ => saved.restore
  let some e := (← allTerms).find? fun e => e.isAppOfArity ``repeats 2 && !e.hasLooseBVars | throwError "no result"
  let (s, n) ← withMainContext do return (← Term.exprToSyntax (e.getArg! 0), ← Term.exprToSyntax e.appArg!)
  evalTactic (← `(tactic| (
    (try repeat_facts)
    (try simp (discharger := omega) only [wrap, Int.toNat_zero, Int.toNat_natCast, List.drop_zero, List.take_length] at *)
    first
    | exact repeats_tmod (by omega) (by omega) (by omega)
    | (have ⟨⟨t, h⟩, ⟨u, k⟩⟩ := repeats_ends $s (n := $n) (by omega)
       generalize repeats $s $n = text at *
       first
       | (rw [h]; simp; done)
       | (subst k; apply last_part; simp only [List.length_append]; omega)))))

/-! ### Finding the function in a generated model -/

/-- Show that the function `n` in a model is strings.Repeat. It calls bits.Mul and
the switch for common strings, which calls another function for its inner switch. -/
elab "link_repeat " n:ident : command => do
  let callee (n : Name) (i : Nat) : Name := n ++ .mkSimple s!"Callee{i}"
  let n := n.getId
  let (mul, switch) := (callee n 0, callee n 1)
  let inner := callee switch 0
  let #[impl, entry, run, step, next, done, panic, written] := idents n
    #["implementation", "entry", "run", "step", "Step.next", "Step.done", "Step.panic", "written"] | return
  let #[mImpl, mWide, halves] := idents mul #["implementation", "Callee1.implementation", "halves"] | return
  let #[sImpl, knows] := idents switch #["implementation", "knows"] | return
  let #[iImpl, common] := idents inner #["implementation", "common"] | return
  let #[pImpl, pCut, begins] := idents (callee inner 0) #["implementation", "Callee0.implementation", "begins"] | return
  let #[follow, check, value, stop] := idents .anonymous #["Vergo.Outcome.bind", "Vergo.Outcome.bindOr", "Vergo.Outcome.done", "Vergo.Outcome.panic"] | return
  linkFunction #[
    ← `(command| theorem $halves (x y : BitVec 64) : $mImpl x y = $mWide x y := by
      show (BitVec.ofNat 64 ($mWide (BitVec.ofNat 64 x.toNat) (BitVec.ofNat 64 y.toNat)).1.toNat,
        BitVec.ofNat 64 ($mWide (BitVec.ofNat 64 x.toNat) (BitVec.ofNat 64 y.toNat)).2.toNat) = _
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]),
    ← `(command| theorem $begins (text s : Text) : $pImpl text s = $value (decide (text.take s.length = s)) := by
      have e : $pCut text s = $value (decide (text.take s.length = s)) := starts $value $stop text s
      rw [$pImpl:ident, e]; rfl),
    ← `(command| theorem $common (n : Int) (s : Text) (low : 0 ≤ n) : Good $value s n ($iImpl n s) := by
      unfold $iImpl
      repeat' first
        | exact good_none _
        | (refine good_bind (bind := $follow) ($begins _ _) ?_
           first
           | refine good_text 32 128 (by rfl) low (by omega) ?_
           | refine good_text 45 128 (by rfl) low (by omega) ?_
           | refine good_text 48 64 (by rfl) low (by omega) ?_
           | refine good_text 61 128 (by rfl) low (by omega) ?_
           | refine good_text 9 64 (by rfl) low (by omega) ?_)
        | refine good_ite (fun _ => ?_) (fun _ => ?_)),
    ← `(command| theorem $knows (s : Text) (n : Int) (low : 0 ≤ n) (long : 0 < s.length) : Good $value s n ($sImpl s n) := by
      obtain ⟨t, b, e, h⟩ := $common n s low
      unfold $sImpl
      rw [if_pos (by omega), e]
      repeat' first
        | exact good_none _
        | exact good_known h
        | refine good_ite (fun _ => ?_) (fun _ => ?_)),
    ← `(command| theorem $written (s : Text) (n : Int) (h : Fits s n) (f : Nat) (hf : n.toNat + 1 ≤ f) : $impl s n f = $done (repeats s n) := by
      refine repeated $next $done $panic (run := $run s n) ?_ ?_ h (product := $mImpl (BitVec.ofInt 64 s.length) (BitVec.ofInt 64 n)) ?_ ?_
        (known := fun s size k => $check ($sImpl s size) k $panic) ?_ ($impl s n) ?_ ?_ f hf
      · intro f s0 s1 s2 t0 t1 t2 h
        have h : $step s n s0 s1 s2 = _ := h
        rw [$run:ident, h]
      · intro f s0 s1 s2 r h
        have h : $step s n s0 s1 s2 = _ := h
        rw [$run:ident, h]
      · intro small
        rw [$halves:ident]
        exact mul_high _ _ (mul_small h.1 small)
      · rw [$halves:ident]; rfl
      · intro size low long
        obtain ⟨t, b, e, h⟩ := $knows s size low long
        exact ⟨t, b, fun k => by show $check ($sImpl s size) k $panic = _; rw [e]; rfl, h⟩
      · intro f r h
        have h : $entry s n = _ := h
        rw [$impl:ident, h]
      · intro f t0 t1 t2 h
        have h : $entry s n = _ := h
        rw [$impl:ident, h])]

end RuleRepeat
