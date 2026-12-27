import RuleText

/- What strconv.Atoi and strconv.ParseInt return for base 10.

   Go reads a short text in a simple loop. It gives a longer one to ParseInt,
   which removes the sign and gives the rest to ParseUint. All of them have the
   same result, `number` with the error `problem`. This is proved here once, for a
   copy of each function as Vergo models it. The model of the inner functions says
   1 for the error ErrRange and 2 for ErrSyntax, and 0 for no error. -/
namespace RuleAtoi
open Lean Meta Elab Tactic RuleArithmetic RuleText

/-- Reads digits behind the number `n`. It stops at the first byte that is no
digit, or where the number becomes too large. -/
def scan : Nat → Text → Nat × Int
  | n, [] => (n, 0)
  | n, c :: s =>
    if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then
      if 18446744073709551615 < n * 10 + (c.toNat - 48) then (18446744073709551615, 1) else scan (n * 10 + (c.toNat - 48)) s
    else (0, 2)

def unsigned (s : Text) : Nat × Int := if s = [] then (0, 2) else scan 0 s

def signed (negative : Bool) (r : Nat × Int) : Int × Int :=
  if r.2 = 2 then (0, 2)
  else if negative then if 9223372036854775808 < r.1 then (-9223372036854775808, 1) else (-(r.1 : Int), 0)
  else if 9223372036854775808 ≤ r.1 then (9223372036854775807, 1) else (r.1, 0)

def parse : Text → Int × Int
  | [] => (0, 2)
  | c :: s => if c = 43 then signed false (unsigned s) else if c = 45 then signed true (unsigned s) else signed false (unsigned (c :: s))

/-- The number that `strconv.Atoi(s)` returns. -/
def number (s : Text) : Int := (parse s).1
/-- Its error: 0 for none, 1 for a number that is too large, 2 for another text. -/
def problem (s : Text) : Int := (parse s).2

/-! ### Go's code -/

theorem wrap (x : Int) (h : -9223372036854775808 ≤ x ∧ x < 9223372036854775808) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]

theorem scan_le (n : Nat) (s : Text) (h : n ≤ 18446744073709551615) : (scan n s).1 ≤ 18446744073709551615 ∧
    ((scan n s).2 = 0 ∨ (scan n s).2 = 1 ∧ (scan n s).1 = 18446744073709551615 ∨ (scan n s).2 = 2) := by
  induction s generalizing n with
  | nil => exact ⟨h, .inl rfl⟩
  | cons c s ih =>
    rw [scan]
    split
    · split
      · simp
      · exact ih _ (by omega)
    · simp

section
variable {S : Type} (next : BitVec 64 → Int → BitVec 64 → Text → Int → S) (done : BitVec 64 → Int → S) (panic : S)

/-- What ParseUint does with a digit. -/
def goDigit (s0 : BitVec 64) (i : Int) (s2 : BitVec 64) (s3 : Text) (s4 : Int) (d : BitVec 8) : S :=
  if d ≥ 10 then done 0 2 else if s0 ≥ 1844674407370955162 then done s2 1
  else if (s0 * 10) + BitVec.ofNat 64 d.toNat < s0 * 10 then done s2 1
  else if (s0 * 10) + BitVec.ofNat 64 d.toNat > s2 then done s2 1
  else next ((s0 * 10) + BitVec.ofNat 64 d.toNat) i s2 s3 s4
def goLetter (s0 : BitVec 64) (i : Int) (s2 : BitVec 64) (s3 : Text) (s4 : Int) (c : BitVec 8) : S :=
  if 97 ≤ c ||| 32 then if c ||| 32 ≤ 122 then goDigit next done s0 i s2 s3 s4 (((c ||| 32) - 97) + 10) else done 0 2 else done 0 2
def goChar (s0 : BitVec 64) (i : Int) (s2 : BitVec 64) (s3 : Text) (s4 : Int) (c : BitVec 8) : S :=
  if 48 ≤ c then if c ≤ 57 then goDigit next done s0 i s2 s3 s4 (c - 48) else goLetter next done s0 i s2 s3 s4 c else goLetter next done s0 i s2 s3 s4 c
/-- One pass of ParseUint. -/
def goUint (s0 : BitVec 64) (s1 : Int) (s2 : BitVec 64) (s3 : Text) (s4 : Int) : S :=
  if (BitVec.ofInt 64 (1 + s1)).toInt < s4 then
    if 0 ≤ (BitVec.ofInt 64 (1 + s1)).toInt ∧ (BitVec.ofInt 64 (1 + s1)).toInt < (s3.length : Int) then
      if ((s3[(BitVec.ofInt 64 (1 + s1)).toInt.toNat]?).getD 0) = 95 then
        goChar next done s0 (BitVec.ofInt 64 (1 + s1)).toInt s2 s3 s4 ((s3[(BitVec.ofInt 64 (1 + s1)).toInt.toNat]?).getD 0)
      else goChar next done s0 (BitVec.ofInt 64 (1 + s1)).toInt s2 s3 s4 ((s3[(BitVec.ofInt 64 (1 + s1)).toInt.toNat]?).getD 0)
    else panic
  else done s0 0

theorem letters (c : BitVec 8) : 97 ≤ c ||| 32 → c ||| 32 ≤ 122 → ((c ||| 32) - 97) + 10 ≥ 10 := by revert c; decide +kernel

theorem char_other (s0 : BitVec 64) (i : Int) (s2 : BitVec 64) (s3 : Text) (s4 : Int) (c : BitVec 8) (h : ¬(48 ≤ c.toNat ∧ c.toNat ≤ 57)) :
    goChar next done s0 i s2 s3 s4 c = done 0 2 := by
  have : goLetter next done s0 i s2 s3 s4 c = done 0 2 := by
    rw [goLetter]
    split
    · split
      · next a b => rw [goDigit, if_pos (letters c a b)]
      · rfl
    · rfl
  rw [goChar, this]
  split
  · split
    · next a b => exact absurd ⟨by simpa [BitVec.le_def] using a, by simpa [BitVec.le_def] using b⟩ h
    · rfl
  · rfl

theorem char_digit (n : Nat) (hn : n ≤ 18446744073709551615) (i : Int) (s3 : Text) (s4 : Int) (c : BitVec 8) (h : 48 ≤ c.toNat ∧ c.toNat ≤ 57) :
    goChar next done (BitVec.ofNat 64 n) i 18446744073709551615 s3 s4 c = if 18446744073709551615 < n * 10 + (c.toNat - 48) then done 18446744073709551615 1
      else next (BitVec.ofNat 64 (n * 10 + (c.toNat - 48))) i 18446744073709551615 s3 s4 := by
  have a : 48 ≤ c := by simpa [BitVec.le_def] using h.1
  have b : c ≤ 57 := by simpa [BitVec.le_def] using h.2
  have d : (c - 48).toNat = c.toNat - 48 := by rw [BitVec.toNat_sub_of_le a]; rfl
  have m : (18446744073709551615 : BitVec 64).toNat = 18446744073709551615 := rfl
  rw [goChar, if_pos a, if_pos b, goDigit, d, if_neg (by rw [ge_iff_le, BitVec.le_def, d]; simp; omega)]
  have e : (BitVec.ofNat 64 n * 10).toNat = n * 10 % 18446744073709551616 := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (10 : BitVec 64).toNat = 10 from rfl]; omega
  have e' : (BitVec.ofNat 64 n * 10 + BitVec.ofNat 64 (c.toNat - 48)).toNat = (n * 10 + (c.toNat - 48)) % 18446744073709551616 := by
    rw [BitVec.toNat_add, e, BitVec.toNat_ofNat]; omega
  by_cases big : 1844674407370955162 ≤ n
  · rw [if_pos (by rw [ge_iff_le, BitVec.le_def, BitVec.toNat_ofNat]; simp; omega), if_pos (by omega)]
  · rw [if_neg (by rw [ge_iff_le, BitVec.le_def, BitVec.toNat_ofNat]; simp; omega)]
    by_cases more : 18446744073709551615 < n * 10 + (c.toNat - 48)
    · rw [if_pos (by rw [BitVec.lt_def, e, e']; omega), if_pos more]
    · rw [if_neg (by rw [BitVec.lt_def, e, e']; omega), if_neg (by rw [gt_iff_lt, BitVec.lt_def, m, e']; omega), if_neg more]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [e', BitVec.toNat_ofNat]

variable {run : Nat → BitVec 64 → Int → BitVec 64 → Text → Int → S}
  (goes : ∀ f s0 s1 s2 s3 s4 t0 t1 t2 t3 t4, goUint next done panic s0 s1 s2 s3 s4 = next t0 t1 t2 t3 t4 → run (f + 1) s0 s1 s2 s3 s4 = run f t0 t1 t2 t3 t4)
  (ends : ∀ f s0 s1 s2 s3 s4 r e, goUint next done panic s0 s1 s2 s3 s4 = done r e → run (f + 1) s0 s1 s2 s3 s4 = done r e)
include goes ends

theorem uint_loop (s : Text) (size : s.length ≤ 9223372036854775807) (k i : Nat) (h : i + k = s.length) (n : Nat) (hn : n ≤ 18446744073709551615)
    (f : Nat) (hf : k < f) :
    run f (BitVec.ofNat 64 n) ((i : Int) - 1) 18446744073709551615 s s.length = done (BitVec.ofNat 64 (scan n (s.drop i)).1) (scan n (s.drop i)).2 := by
  have w : i ≤ 9223372036854775807 → (BitVec.ofInt 64 (1 + ((i : Int) - 1))).toInt = (i : Int) := fun _ => by rw [wrap _ (by omega)]; omega
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  induction k generalizing i n f with
  | zero =>
    refine ends _ _ _ _ _ _ _ _ ?_
    rw [goUint, w (by omega), if_neg (by omega), List.drop_eq_nil_of_le (by omega)]; rfl
  | succ k ih =>
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have cut : s.drop i = s[i] :: s.drop (i + 1) := List.drop_eq_getElem_cons ..
    have pass : goUint next done panic (BitVec.ofNat 64 n) ((i : Int) - 1) 18446744073709551615 s s.length =
        goChar next done (BitVec.ofNat 64 n) i 18446744073709551615 s s.length s[i] := by
      rw [goUint, w (by omega), if_pos (by omega), if_pos (by omega), Int.toNat_natCast, List.getElem?_eq_getElem (by omega), Option.getD_some]
      split <;> rfl
    rw [cut, scan]
    by_cases d : 48 ≤ s[i].toNat ∧ s[i].toNat ≤ 57
    · rw [char_digit next done n hn _ _ _ _ d] at pass
      rw [if_pos d]
      by_cases more : 18446744073709551615 < n * 10 + (s[i].toNat - 48)
      · rw [if_pos more] at pass ⊢
        exact ends _ _ _ _ _ _ _ _ pass
      · rw [if_neg more] at pass ⊢
        rw [goes _ _ _ _ _ _ _ _ _ _ _ pass]
        have := ih (i + 1) (by omega) _ (Nat.le_of_not_lt more) (fun _ => by rw [wrap _ (by omega)]; omega) f (by omega)
        rwa [show ((i + 1 : Nat) : Int) - 1 = i by omega] at this
    · rw [char_other next done _ _ _ _ _ _ d] at pass
      rw [if_neg d]
      exact ends _ _ _ _ _ _ _ _ pass

/-- Go's ParseUint returns `unsigned`. -/
theorem uint (s : Text) (size : (s.length : Int) ≤ 9223372036854775807) (whole : Nat → S)
    (h : ∀ f, whole f = if s = [] then done 0 2 else run f 0 (-1) 18446744073709551615 s s.length) (f : Nat) (hf : s.length < f) :
    whole f = done (BitVec.ofNat 64 (unsigned s).1) (unsigned s).2 := by
  rw [h, unsigned]
  split
  · rfl
  · exact uint_loop next done panic goes ends s (by omega) s.length 0 (by omega) 0 (by omega) f hf
end

section
variable {S : Type} (done : Int → Int → S) (panic : S)

/-- What ParseInt does with the result of ParseUint. The parameters are the
greatest positive number and the least one, as the model writes them. -/
def goPlus (lim : BitVec 64) (most : Int) (b : BitVec 64 × Int) : S :=
  if b.2 ≠ 0 then if b.2 ≠ 1 then done 0 b.2 else if b.1 ≥ lim then done most 1 else done (BitVec.ofNat 64 b.1.toNat).toInt 0
  else if b.1 ≥ lim then done most 1 else done (BitVec.ofNat 64 b.1.toNat).toInt 0
def goMinus (lim : BitVec 64) (least : Int) (b : BitVec 64 × Int) : S :=
  if b.2 ≠ 0 then if b.2 ≠ 1 then done 0 b.2 else if b.1 > lim then done least 1 else done (BitVec.ofInt 64 ((0 : Int) - (BitVec.ofNat 64 b.1.toNat).toInt)).toInt 0
  else if b.1 > lim then done least 1 else done (BitVec.ofInt 64 ((0 : Int) - (BitVec.ofNat 64 b.1.toNat).toInt)).toInt 0

/-- Go's ParseInt, with `call` for ParseUint. -/
def goInt (call : Text → (BitVec 64 × Int → S) → S) (lim : BitVec 64) (most least : Int) (s : Text) : S :=
  if s = [] then done (0 : Int) 2 else if 0 ≤ 0 ∧ 0 < (s.length : Int) then
    if ((s[(Int.toNat 0)]?).getD 0) = 43 then
      if 0 ≤ 1 ∧ 1 ≤ (s.length : Int) ∧ (s.length : Int) ≤ (s.length : Int) then
        call ((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 1)) (goPlus done lim most) else panic
    else if ((s[(Int.toNat 0)]?).getD 0) = 45 then
      if 0 ≤ 1 ∧ 1 ≤ (s.length : Int) ∧ (s.length : Int) ≤ (s.length : Int) then
        call ((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 1)) (goMinus done lim least) else panic
    else call s (goPlus done lim most)
  else panic

theorem unsigned_le (s : Text) : (unsigned s).1 ≤ 18446744073709551615 ∧
    ((unsigned s).2 = 0 ∨ (unsigned s).2 = 1 ∧ (unsigned s).1 = 18446744073709551615 ∨ (unsigned s).2 = 2) := by
  rw [unsigned]
  split
  · simp
  · exact scan_le _ _ (by omega)

theorem small_word (n : Nat) (h : n < 9223372036854775808) : (BitVec.ofNat 64 (BitVec.ofNat 64 n).toNat).toInt = n := by
  rw [BitVec.toNat_ofNat, BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega

theorem plus (s : Text) : goPlus done 9223372036854775808 9223372036854775807 (BitVec.ofNat 64 (unsigned s).1, (unsigned s).2) =
    done (signed false (unsigned s)).1 (signed false (unsigned s)).2 := by
  have ⟨most, codes⟩ := unsigned_le s
  generalize unsigned s = r at *
  obtain ⟨n, e⟩ := r
  simp only at most codes
  have ge : (BitVec.ofNat 64 n ≥ 9223372036854775808) = (9223372036854775808 ≤ n) := by
    rw [ge_iff_le, BitVec.le_def, BitVec.toNat_ofNat, show (9223372036854775808 : BitVec 64).toNat = 9223372036854775808 from rfl, Nat.mod_eq_of_lt (by omega)]
  simp only [goPlus, signed, ge]
  by_cases big : 9223372036854775808 ≤ n
  · rcases codes with rfl | ⟨rfl, _⟩ | rfl <;> simp [big]
  · rcases codes with rfl | ⟨rfl, _⟩ | rfl
    · simp only [big, small_word n (by omega)]; simp
    · omega
    · simp

theorem minus (s : Text) : goMinus done 9223372036854775808 (-9223372036854775808) (BitVec.ofNat 64 (unsigned s).1, (unsigned s).2) =
    done (signed true (unsigned s)).1 (signed true (unsigned s)).2 := by
  have ⟨most, codes⟩ := unsigned_le s
  generalize unsigned s = r at *
  obtain ⟨n, e⟩ := r
  simp only at most codes
  have gt : (BitVec.ofNat 64 n > 9223372036854775808) = (9223372036854775808 < n) := by
    rw [gt_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat, show (9223372036854775808 : BitVec 64).toNat = 9223372036854775808 from rfl, Nat.mod_eq_of_lt (by omega)]
  simp only [goMinus, signed, gt]
  by_cases big : 9223372036854775808 < n
  · rcases codes with rfl | ⟨rfl, _⟩ | rfl <;> simp [big]
  · rcases codes with rfl | ⟨rfl, _⟩ | rfl
    · have : (BitVec.ofInt 64 ((0 : Int) - (BitVec.ofNat 64 (BitVec.ofNat 64 n).toNat).toInt)).toInt = -(n : Int) := by
        by_cases edge : n = 9223372036854775808
        · subst edge; decide
        · rw [small_word n (by omega), wrap _ (by omega)]; omega
      simp only [big, this]; simp
    · omega
    · simp

/-- Go's ParseInt returns `number` and `problem`. -/
theorem int (call : Text → (BitVec 64 × Int → S) → S) (s : Text)
    (h : ∀ t : Text, t.length ≤ s.length → ∀ k, call t k = k (BitVec.ofNat 64 (unsigned t).1, (unsigned t).2)) :
    goInt done panic call 9223372036854775808 9223372036854775807 (-9223372036854775808) s = done (number s) (problem s) := by
  rw [goInt, number, problem]
  cases s with
  | nil => rfl
  | cons c s =>
    have size : 0 ≤ 1 ∧ 1 ≤ ((c :: s).length : Int) ∧ ((c :: s).length : Int) ≤ ((c :: s).length : Int) := by simp only [List.length_cons]; omega
    have rest : (((c :: s).take (Int.toNat ((c :: s).length : Int))).drop (Int.toNat 1)) = s := by simp
    have first : (((c :: s)[(Int.toNat 0)]?).getD 0) = c := rfl
    rw [if_neg (by simp), if_pos (by simp only [List.length_cons]; omega), first, if_pos size, if_pos size, rest, h s (by simp), h s (by simp), h _ (Nat.le_refl _), parse]
    split
    · exact plus done s
    · split
      · exact minus done s
      · exact plus done _
end

/-! ### The loop for short texts -/

/-- Reads digits as the loop for short texts does. -/
def short (n : Nat) : Text → Option Nat
  | [] => some n
  | c :: s => if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then short (n * 10 + (c.toNat - 48)) s else none

theorem scan_short (n k : Nat) (s : Text) (h : n < 10 ^ k) (size : k + s.length ≤ 18) :
    scan n s = match short n s with | some m => (m, 0) | none => (0, 2) := by
  induction s generalizing n k with
  | nil => rfl
  | cons c s ih =>
    simp only [List.length_cons] at size
    have : 10 ^ (k + 1) ≤ 10 ^ 18 := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.pow_succ] at this
    rw [scan, short]
    split
    · rw [if_neg (by omega), ih _ (k + 1) (by rw [Nat.pow_succ]; omega) (by omega)]
    · rfl
theorem short_lt (n k m : Nat) (s : Text) (h : n < 10 ^ k) (e : short n s = some m) : m < 10 ^ (k + s.length) := by
  induction s generalizing n k with
  | nil => simp only [short, Option.some.injEq] at e; subst e; simpa using h
  | cons c s ih =>
    rw [short] at e
    split at e
    · have := ih _ (k + 1) (by rw [Nat.pow_succ]; omega) e
      rwa [List.length_cons, Nat.add_comm s.length, ← Nat.add_assoc]
    · cases e

section
variable {S : Type} (next : Int → Int → Text → Int → S) (done : Int → Int → S) (panic : S) (slow : S)

def goAtoi (s : Text) (s0 s1 : Int) (s2 : Text) (s3 : Int) : S :=
  if (BitVec.ofInt 64 (1 + s1)).toInt < s3 then
    if 0 ≤ (BitVec.ofInt 64 (1 + s1)).toInt ∧ (BitVec.ofInt 64 (1 + s1)).toInt < (s2.length : Int) then
      if (((s2[(BitVec.ofInt 64 (1 + s1)).toInt.toNat]?).getD 0) - 48) > 9 then done 0 2
      else next (BitVec.ofInt 64 ((BitVec.ofInt 64 (s0 * 10)).toInt + (BitVec.ofNat 64 (((s2[(BitVec.ofInt 64 (1 + s1)).toInt.toNat]?).getD 0) - 48).toNat).toInt)).toInt
        (BitVec.ofInt 64 (1 + s1)).toInt s2 s3
    else panic
  else if 0 ≤ 0 ∧ 0 < (s.length : Int) then
    if ((s[(Int.toNat 0)]?).getD 0) = 45 then done (BitVec.ofInt 64 (0 - s0)).toInt 0 else done s0 0
  else panic

/-- The start of the loop behind a sign. -/
def goRest (s : Text) : S :=
  if 0 ≤ 1 ∧ 1 ≤ (s.length : Int) ∧ (s.length : Int) ≤ (s.length : Int) then
    if (((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 1)).length : Int) < 1 then done 0 2
    else next 0 (-1) ((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 1)) (((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 1)).length : Int)
  else panic
def goShort (size : Int) (s : Text) : S :=
  if 0 < (s.length : Int) then if (s.length : Int) < size then
      if 0 ≤ 0 ∧ 0 < (s.length : Int) then
        if ((s[(Int.toNat 0)]?).getD 0) = 45 then goRest next done panic s
        else if 0 ≤ 0 ∧ 0 < (s.length : Int) then
          if ((s[(Int.toNat 0)]?).getD 0) = 43 then goRest next done panic s else next 0 (-1) s (s.length : Int)
        else panic
      else panic
    else slow
  else slow
/-- What Go does before the loop. Go asks how many bits an int has for each length. -/
def goStart (s : Text) : S :=
  if false then if 0 < (s.length : Int) then if (s.length : Int) < 10 then
          if 0 ≤ 0 ∧ 0 < (s.length : Int) then
            if ((s[(Int.toNat 0)]?).getD 0) = 45 then goRest next done panic s
            else if 0 ≤ 0 ∧ 0 < (s.length : Int) then
              if ((s[(Int.toNat 0)]?).getD 0) = 43 then goRest next done panic s else next 0 (-1) s (s.length : Int)
            else panic
          else panic
        else if true then goShort next done panic slow 19 s else slow
      else if true then goShort next done panic slow 19 s else slow
  else if true then goShort next done panic slow 19 s else slow

variable {s : Text} {run : Nat → Int → Int → Text → Int → S}
  (goes : ∀ f s0 s1 s2 s3 t0 t1 t2 t3, goAtoi next done panic s s0 s1 s2 s3 = next t0 t1 t2 t3 → run (f + 1) s0 s1 s2 s3 = run f t0 t1 t2 t3)
  (ends : ∀ f s0 s1 s2 s3 r e, goAtoi next done panic s s0 s1 s2 s3 = done r e → run (f + 1) s0 s1 s2 s3 = done r e)
include goes ends

theorem short_loop (present : 0 < s.length) (t : Text) (size : t.length ≤ 18) (k i : Nat) (h : i + k = t.length) (n : Nat) (hn : n < 10 ^ i) (f : Nat) (hf : k < f) :
    run f n ((i : Int) - 1) t t.length = match short n (t.drop i) with
      | some m => done (if (s[0]?).getD 0 = 45 then -(m : Int) else m) 0
      | none => done 0 2 := by
  have w : i ≤ 18 → (BitVec.ofInt 64 (1 + ((i : Int) - 1))).toInt = (i : Int) := fun _ => by rw [wrap _ (by omega)]; omega
  have small : i ≤ 18 → 10 ^ i ≤ 10 ^ 18 := fun h => Nat.pow_le_pow_right (by omega) h
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  induction k generalizing i n f with
  | zero =>
    rw [List.drop_eq_nil_of_le (by omega), short]
    have := small (by omega)
    refine ends _ _ _ _ _ _ _ ?_
    rw [goAtoi, w (by omega), if_neg (by omega), if_pos (by omega), wrap _ (by omega), Int.zero_sub, Int.toNat_zero]
    split <;> rfl
  | succ k ih =>
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have cut : t.drop i = t[i] :: t.drop (i + 1) := List.drop_eq_getElem_cons ..
    have : 10 ^ (i + 1) ≤ 10 ^ 18 := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.pow_succ] at this
    have c := t[i].isLt
    have pass : goAtoi next done panic s n ((i : Int) - 1) t t.length = if t[i] - 48 > 9 then done 0 2 else
        next (BitVec.ofInt 64 ((BitVec.ofInt 64 ((n : Int) * 10)).toInt + (BitVec.ofNat 64 (t[i] - 48).toNat).toInt)).toInt i t t.length := by
      rw [goAtoi, w (by omega), if_pos (by omega), if_pos (by omega), Int.toNat_natCast, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [cut, short]
    by_cases d : 48 ≤ t[i].toNat ∧ t[i].toNat ≤ 57
    · have e : (t[i] - 48).toNat = t[i].toNat - 48 := by rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using d.1)]; rfl
      have digit : (BitVec.ofNat 64 (t[i].toNat - 48)).toInt = ((t[i].toNat - 48 : Nat) : Int) := by
        rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [if_neg (by rw [gt_iff_lt, BitVec.lt_def, e]; simp; omega), e, digit, wrap ((n : Int) * 10) (by omega), wrap _ (by omega)] at pass
      rw [if_pos d, goes _ _ _ _ _ _ _ _ _ pass]
      have := ih (i + 1) (by omega) (n * 10 + (t[i].toNat - 48)) (by rw [Nat.pow_succ]; omega) (fun _ => by rw [wrap _ (by omega)]; omega)
        (fun h => Nat.pow_le_pow_right (by omega) h) f (by omega)
      rw [show ((i + 1 : Nat) : Int) - 1 = i by omega] at this
      rw [← this]; congr 1
    · have e : (t[i] - 48).toNat = (t[i].toNat + 208) % 256 := by
        rw [BitVec.toNat_sub, show (48 : BitVec 8).toNat = 48 from rfl]; omega
      rw [if_pos (by rw [gt_iff_lt, BitVec.lt_def, e]; simp; omega)] at pass
      rw [if_neg d]
      exact ends _ _ _ _ _ _ _ pass

omit goes ends in
theorem unsigned_short (t : Text) (present : t ≠ []) (size : t.length ≤ 18) (negative : Bool) :
    signed negative (unsigned t) = match short 0 t with
      | some m => (if negative then -(m : Int) else m, 0)
      | none => (0, 2) := by
  rw [unsigned, if_neg present, scan_short 0 0 t (by omega) (by omega)]
  cases e : short 0 t with
  | none => rfl
  | some m =>
    have := short_lt 0 0 m t (by omega) e
    have : 10 ^ (0 + t.length) ≤ 10 ^ 18 := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [signed]
    have a : ¬9223372036854775808 < m := by omega
    have b : ¬9223372036854775808 ≤ m := by omega
    cases negative <;> simp [a, b]

/-- Go's Atoi returns `number` and `problem`. -/
theorem atoi (whole : Nat → S)
    (h1 : ∀ f r e, goStart next done panic slow s = done r e → whole f = done r e)
    (h2 : ∀ f t0 t1 t2 t3, goStart next done panic slow s = next t0 t1 t2 t3 → whole f = run f t0 t1 t2 t3)
    (same : slow = done (number s) (problem s)) (f : Nat) (hf : s.length < f) : whole f = done (number s) (problem s) := by
  have start : goStart next done panic slow s = goShort next done panic slow 19 s := rfl
  rw [start] at h1 h2
  by_cases size : 0 < s.length ∧ s.length < 19
  · obtain ⟨a, b⟩ := size
    have loop := short_loop next done panic goes ends a
    rw [goShort, if_pos (by omega), if_pos (by omega), if_pos (by omega)] at h1 h2
    rw [number, problem]
    match s, a with
    | c :: s, _ =>
      simp only [List.length_cons] at b hf
      have rest : (((c :: s).take (Int.toNat ((c :: s).length : Int))).drop (Int.toNat 1)) = s := by simp
      have first : (((c :: s)[(Int.toNat 0)]?).getD 0) = c := rfl
      have first' : (((c :: s)[0]?).getD 0) = c := rfl
      have behind : goRest next done panic (c :: s) = if (s.length : Int) < 1 then done 0 2 else next 0 (-1) s s.length := by
        rw [goRest, if_pos (by simp only [List.length_cons]; omega), rest]
      rw [first, behind] at h1 h2
      rw [first'] at loop
      have signs (negative : Bool) (hc : (c = 45) = (negative = true)) (e : parse (c :: s) = signed negative (unsigned s))
          (h1 : ∀ f r e, (if (s.length : Int) < 1 then done 0 2 else next 0 (-1) s s.length) = done r e → whole f = done r e)
          (h2 : ∀ f t0 t1 t2 t3, (if (s.length : Int) < 1 then done 0 2 else next 0 (-1) s s.length) = next t0 t1 t2 t3 → whole f = run f t0 t1 t2 t3) :
          whole f = done (parse (c :: s)).1 (parse (c :: s)).2 := by
        rw [e]
        by_cases none : s = []
        · subst none; exact h1 _ _ _ rfl
        · have : 0 < s.length := List.length_pos_iff.mpr none
          rw [h2 f 0 (-1) s s.length (if_neg (by omega)), unsigned_short s none (by omega)]
          have := loop s (by omega) s.length 0 (by omega) 0 (by omega) f (by omega)
          rw [show ((0 : Nat) : Int) - 1 = -1 from rfl, List.drop_zero] at this
          refine this.trans ?_
          simp only [hc]
          cases short 0 s <;> rfl
      by_cases p : c = 45
      · subst p
        exact signs true (by simp) rfl (by simpa using h1) (by simpa using h2)
      · rw [if_neg p, if_pos (by simp only [List.length_cons]; omega)] at h1 h2
        by_cases q : c = 43
        · subst q
          exact signs false (by simp) rfl (by simpa using h1) (by simpa using h2)
        · rw [if_neg q] at h1 h2
          rw [parse, if_neg q, if_neg p, h2 f 0 (-1) (c :: s) (c :: s).length rfl, unsigned_short _ (by simp) (by simp only [List.length_cons]; omega)]
          have := loop (c :: s) (by simp only [List.length_cons]; omega) (c :: s).length 0 (by omega) 0 (by omega) f (by simp only [List.length_cons]; omega)
          rw [show ((0 : Nat) : Int) - 1 = -1 from rfl, List.drop_zero] at this
          refine this.trans ?_
          simp only [p]
          cases short 0 (c :: s) <;> rfl
  · refine h1 _ _ _ ?_
    rw [goShort]
    split
    · rw [if_neg (by omega)]; exact same
    · exact same
end

/-! ### What is known about the result -/

theorem number_nil : number [] = 0 := rfl
theorem problem_nil : problem [] = 2 := rfl

theorem signed_known (negative : Bool) (t : Text) : let r := signed negative (unsigned t)
    (r.2 = 0 ∨ r.2 = 1 ∨ r.2 = 2) ∧ (-9223372036854775808 ≤ r.1 ∧ r.1 ≤ 9223372036854775807) ∧ (r.2 = 2 → r.1 = 0) ∧ (negative = false → 0 ≤ r.1) := by
  have := unsigned_le t
  cases negative <;> simp only [signed] <;> repeat' split
  all_goals first | contradiction | (simp; done) | (simp; omega) | omega

/-- What Atoi returns for any text. -/
theorem atoi_known (s : Text) : (0 ≤ problem s ∧ problem s ≤ 2) ∧ (-9223372036854775808 ≤ number s ∧ number s ≤ 9223372036854775807) ∧
    (problem s = 2 → number s = 0) ∧ (s.length = 0 → problem s = 2) := by
  match s with
  | [] => exact ⟨by decide, by decide, fun _ => rfl, fun _ => rfl⟩
  | c :: s =>
    rw [number, problem, parse]
    split
    · have := signed_known false s; simp only at this; exact ⟨by omega, by omega, this.2.2.1, by simp⟩
    · split
      · have := signed_known true s; simp only at this; exact ⟨by omega, by omega, this.2.2.1, by simp⟩
      · have := signed_known false (c :: s); simp only at this; exact ⟨by omega, by omega, this.2.2.1, by simp⟩

/-- A number below 0 starts with a minus sign. -/
theorem sign (s : Text) : (s[0]?).getD 0 = 45 ∨ 0 ≤ number s := by
  match s with
  | [] => exact .inr (by decide)
  | c :: s =>
    by_cases m : c = 45
    · exact .inl m
    · right
      rw [number, parse, if_neg m]
      split
      · exact (signed_known false s).2.2.2 rfl
      · exact (signed_known false (c :: s)).2.2.2 rfl

theorem scan_digits (n : Nat) (s : Text) (h : (scan n s).2 = 0) : ∀ c ∈ s, 48 ≤ c ∧ c ≤ 57 := by
  induction s generalizing n with
  | nil => simp
  | cons c s ih =>
    rw [scan] at h
    split at h
    · next d =>
      split at h
      · simp at h
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simpa [BitVec.le_def] using d
        · exact ih _ h x hx
    · simp at h
theorem unsigned_digits (negative : Bool) (s : Text) (h : (signed negative (unsigned s)).2 = 0) : s ≠ [] ∧ ∀ c ∈ s, 48 ≤ c ∧ c ≤ 57 := by
  by_cases e : s = []
  · subst e; cases negative <;> simp [signed, unsigned] at h
  · refine ⟨e, scan_digits 0 s ?_⟩
    rw [unsigned, if_neg e] at h
    have := scan_le 0 s (by omega)
    cases negative <;> simp only [signed] at h <;> (repeat' split at h) <;> simp at h <;> omega

/-- A text without an error has only digits behind a sign. -/
theorem digit_at (s : Text) (i : Nat) (d : BitVec 8) : problem s = 0 → i < s.length →
    (48 ≤ (s[i]?).getD d ∧ (s[i]?).getD d ≤ 57) ∨ i = 0 ∧ 1 < s.length ∧ ((s[i]?).getD d = 43 ∨ (s[i]?).getD d = 45) := by
  match s with
  | [] => intro _ h; exact absurd h (Nat.not_lt_zero _)
  | c :: s =>
    intro h size
    rw [problem, parse] at h
    have rest (negative : Bool) (hc : c = 43 ∨ c = 45) (h : (signed negative (unsigned s)).2 = 0) :
        (48 ≤ ((c :: s)[i]?).getD d ∧ ((c :: s)[i]?).getD d ≤ 57) ∨ i = 0 ∧ 1 < (c :: s).length ∧ (((c :: s)[i]?).getD d = 43 ∨ ((c :: s)[i]?).getD d = 45) := by
      have ⟨a, b⟩ := unsigned_digits negative s h
      cases i with
      | zero => exact .inr ⟨rfl, by have := List.length_pos_iff.mpr a; simp only [List.length_cons]; omega, hc⟩
      | succ i =>
        left
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at size
        rw [List.getElem?_cons_succ, List.getElem?_eq_getElem size]
        exact b _ (List.getElem_mem size)
    split at h
    · next e => exact rest false (.inl e) h
    · split at h
      · next e => exact rest true (.inr e) h
      · left
        rw [List.getElem?_eq_getElem size]
        exact (unsigned_digits false _ h).2 _ (List.getElem_mem size)

/-! ### Texts that a number was written to -/

def readDigits (n : Nat) (s : Text) : Nat := s.foldl (fun n c => n * 10 + (c.toNat - 48)) n

theorem read_ge (n : Nat) (s : Text) : n ≤ readDigits n s := by
  induction s generalizing n with
  | nil => exact Nat.le_refl _
  | cons c s ih => exact Nat.le_trans (by omega) (ih (n * 10 + (c.toNat - 48)))
theorem scan_read (n : Nat) (s : Text) (each : ∀ c ∈ s, 48 ≤ c.toNat ∧ c.toNat ≤ 57) (h : n ≤ 18446744073709551615) :
    scan n s = if 18446744073709551615 < readDigits n s then (18446744073709551615, 1) else (readDigits n s, 0) := by
  induction s generalizing n with
  | nil => rw [if_neg (by simpa [readDigits] using h)]; rfl
  | cons c s ih =>
    have more := read_ge (n * 10 + (c.toNat - 48)) s
    have step : readDigits n (c :: s) = readDigits (n * 10 + (c.toNat - 48)) s := rfl
    rw [scan, if_pos (each c (by simp)), step]
    split
    · rw [if_pos (by omega)]
    · exact ih _ (fun x hx => each x (by simp [hx])) (by omega)

/-- Atoi reads the text of any number, also one that is too large. -/
theorem written (n : Int) (t : Text) (h : ∃ front : Text, front ≠ [] ∧ readDigits 0 front = n.natAbs ∧ (∀ c ∈ front, 48 ≤ c.toNat ∧ c.toNat ≤ 57) ∧
    t = if n < 0 then 45 :: front else front) :
    number t = max (-9223372036854775808) (min n 9223372036854775807) ∧
      problem t = if -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807 then 0 else 1 := by
  obtain ⟨front, some, value, each, rfl⟩ := h
  have all : unsigned front = if 18446744073709551615 < n.natAbs then (18446744073709551615, 1) else (n.natAbs, 0) := by
    rw [unsigned, if_neg some, scan_read 0 front each (by omega), value]
  have main : parse (if n < 0 then 45 :: front else front) = signed (decide (n < 0)) (unsigned front) := by
    by_cases neg : n < 0
    · simp only [neg]; rfl
    · match front with
      | c :: front =>
        have c' := each c (by simp)
        simp only [neg, if_false, decide_false]
        rw [parse, if_neg (by rintro rfl; simp at c'), if_neg (by rintro rfl; simp at c')]
  rw [number, problem, main, all]
  by_cases neg : n < 0 <;> simp only [neg, signed, decide_true, decide_false] <;> (repeat' split) <;> simp_all <;> omega

theorem digits_short {digits : Nat → Nat → Text → Text} (h0 : ∀ n r, digits 0 n r = r)
    (h1 : ∀ k n r, digits (k + 1) n r = if n < 10 then BitVec.ofNat 8 (48 + n) :: r else digits k (n / 10) (BitVec.ofNat 8 (48 + n % 10) :: r))
    (m k n : Nat) (r : Text) (h : n < 10 ^ (m + 1)) : (digits k n r).length ≤ m + 1 + r.length := by
  induction k generalizing m n r with
  | zero => rw [h0]; omega
  | succ k ih =>
    rw [h1]
    split
    · rw [List.length_cons]; omega
    · cases m with
      | zero => omega
      | succ m =>
        have := ih m (n / 10) (BitVec.ofNat 8 (48 + n % 10) :: r) (by rw [Nat.pow_succ] at h; omega)
        rw [List.length_cons] at this
        omega

/-- The text of an int is short. -/
theorem decimal_short {digits : Nat → Nat → Text → Text} (h0 : ∀ n r, digits 0 n r = r)
    (h1 : ∀ k n r, digits (k + 1) n r = if n < 10 then BitVec.ofNat 8 (48 + n) :: r else digits k (n / 10) (BitVec.ofNat 8 (48 + n % 10) :: r))
    (n : Int) (h : -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807) :
    ((if n < 0 then 45 :: digits (n.natAbs + 1) n.natAbs [] else digits (n.natAbs + 1) n.natAbs [] : Text).length : Int) ≤ 20 := by
  have := digits_short h0 h1 18 (n.natAbs + 1) n.natAbs [] (by omega)
  simp only [List.length_nil] at this
  split <;> (try rw [List.length_cons]) <;> omega

/-! ### Tactics -/

/-- `number` or `problem` of a constant text, with a proof. -/
def constant? (e : Expr) : MetaM (Option Expr) := do
  if e.hasFVar || e.hasMVar || e.hasLooseBVars then return none
  try
    let v := toExpr (← unsafe evalExpr Int (mkConst ``Int) e)
    let same ← mkEq e v
    let proof ← mkExpectedTypeHint (← mkEqRefl v) same
    unless Kernel.isDefEqGuarded (← getEnv) {} e v do return none
    return some proof
  catch _ => return none

/-- Add what is known about each result. -/
elab "atoi_facts" : tactic => do
  let all ← allTerms
  let mut texts : Array Expr := #[]
  for e in all do
    if (e.isAppOfArity ``number 1 || e.isAppOfArity ``problem 1) && !e.hasLooseBVars && !texts.contains e.appArg! then texts := texts.push e.appArg!
  if texts.isEmpty then throwError "no result"
  for s in texts do
    for f in [``number, ``problem] do
      let e := mkApp (mkConst f) s
      if !s.hasFVar then learn do
        let some proof ← constant? e | throwError "no constant"
        return proof
      else
        -- A text that is equal to a constant has the same result.
        for d in ← withMainContext getLCtx do
          if d.isImplementationDetail then continue
          let some (_, a, b) := d.type.eq? | continue
          let (c, h) := if a == s then (b, pure d.toExpr) else (a, mkEqSymm d.toExpr)
          unless (a == s || b == s) && c.listLit?.isSome do continue
          learn do
            let some proof ← constant? (mkApp (mkConst f) c) | throwError "no constant"
            mkEqTrans (← mkCongrArg (mkConst f) (← h)) proof
    if s.hasFVar then
      learn (return mkApp (mkConst ``atoi_known) s)
      let mut first := false
      for x in all do
        let (``Option.getD, #[_, get, d]) := x.getAppFnArgs | continue
        let (``GetElem?.getElem?, #[_, _, _, _, _, l, i]) := get.getAppFnArgs | continue
        if l == s && !x.hasLooseBVars then
          learn (return mkApp3 (mkConst ``digit_at) s i d)
          unless first do learn (return mkApp (mkConst ``sign) s)
          first := true

/-- Atoi accepts every text, also one that a number was written to. The proof of
a rule has the theorem `atoi_size` about these. -/
elab "atoi_fits" : tactic => do
  let size := `atoi_size
  unless (← getEnv).contains size do throwError "no number"
  let mut found := #[]
  for e in ← allTerms do
    let .app (.const (.str _ "decimal") _) n := e | continue
    if e.hasLooseBVars || found.contains n then continue
    found := found.push n
    learn do
      let fact := mkApp (mkConst size) n
      let .forallE _ range _ _ ← inferType fact | throwError "no range"
      let m ← mkFreshExprMVar range
      let rest ← Elab.runTactic m.mvarId! (← `(tactic| omega))
      unless rest.1.isEmpty do throwError "no range"
      return mkApp fact (← instantiateMVars m)
  if found.isEmpty then throwError "no number"
  evalTactic (← `(tactic| omega))

/-- Prove a goal about the results. -/
macro "atoi_rule" : tactic => `(tactic| (
  refine Classical.byContradiction fun wrong => ?_
  (try simp only [number_nil, problem_nil, Int.reduceToNat, ne_eq, Classical.not_not, decide_eq_true_eq, decide_eq_false_iff_not] at *)
  atoi_facts
  (try simp only [BitVec.le_def, BitVec.lt_def, BitVec.toNat_eq, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat, Nat.reducePow, Nat.reduceMod, gt_iff_lt, ge_iff_le] at *)
  first | omega | (simp_all <;> omega) | (simp_all; done) | grind))

/-! ### The functions in a model -/

def bind : Ident := mkIdent `_root_.Vergo.Run.bind
def bindOr : Ident := mkIdent `_root_.Vergo.Outcome.bindOr

open Command in
/-- Show that the functions with the names `u` and `i` in a model are ParseUint and ParseInt. -/
def linkInt (u i : Name) : CommandElabM Unit := do
  let #[impl, run, step, next, done, panic, ran, exhausted, written_] := idents u
    #["implementation", "run", "step", "Step.next", "Step.done", "Step.panic", "Step.ran", "Step.exhausted", "written"] | return
  let uint_ ← `(command|
    theorem $written_ (s : Text) (h : (s.length : Int) ≤ 9223372036854775807) (f : Nat) (hf : s.length < f) :
        $impl s f = $done (BitVec.ofNat 64 (unsigned s).1) (unsigned s).2 := by
      refine uint $next $done $panic (run := $run s) ?_ ?_ s h ($impl s) ?_ f hf
      · intro f s0 s1 s2 s3 s4 t0 t1 t2 t3 t4 h
        have h : $step s s0 s1 s2 s3 s4 = _ := h
        rw [$run:ident, h]
      · intro f s0 s1 s2 s3 s4 r e h
        have h : $step s s0 s1 s2 s3 s4 = _ := h
        rw [$run:ident, h]
      · intro f
        by_cases e : s = []
        · subst e; rfl
        · rw [if_neg e, $impl:ident, $(mkIdent (`_root_ ++ u ++ `entry)):ident, if_neg e]; rfl)
  let #[impl', done', panic', ran', exhausted', written'] := idents i #["implementation", "Step.done", "Step.panic", "ran0", "Step.exhausted", "written"] | return
  let _ := (ran, exhausted)
  -- ParseInt is there in two forms: Go can ask it for the size of an int, too.
  let form (lim most least : Term) : CommandElabM Syntax := `(command|
    theorem $written' (s : Text) (h : (s.length : Int) ≤ 9223372036854775807) (f : Nat) (hf : s.length < f) :
        $impl' s f = $done' (number s) (problem s) := by
      refine Eq.trans (b := goInt $done' $panic' (fun t k => $bind:ident ($ran' ($impl t f)) k $panic' $exhausted') $lim $most $least s) rfl ?_
      refine int $done' $panic' _ s fun t ht k => ?_
      show $bind:ident ($ran' ($impl t f)) k _ _ = _
      rw [$written_:ident t (by omega) f (by omega)]
      rfl)
  let env ← getEnv
  linkFunction #[uint_, ← form (← `((9223372036854775808 : BitVec 64))) (← `((9223372036854775807 : Int)))
    (← `((BitVec.ofInt 64 ((0 : Int) - (BitVec.ofNat 64 (9223372036854775808 : BitVec 64).toNat).toInt)).toInt))]
  if (← getEnv).contains (i ++ `written) || !env.contains (i ++ `implementation) then return
  let lim ← `((if (BitVec.ofInt 64 (BitVec.ofInt 64 (64 - 1)).toInt).toNat < 64 then ((1 : BitVec 64) <<< (BitVec.ofInt 64 (BitVec.ofInt 64 (64 - 1)).toInt).toNat) else 0))
  linkFunction #[uint_, ← form lim (← `((BitVec.ofNat 64 ($lim - 1).toNat).toInt)) (← `((BitVec.ofInt 64 ((0 : Int) - (BitVec.ofNat 64 ($lim).toNat).toInt)).toInt))]

open Command in
/-- Show what the function `n` of package strconv returns that calls another one and
turns its error into another one. This holds if the model only says whether
there is an error. -/
def linkOuter (n : Name) : CommandElabM Unit := do
  let #[impl, done, written_] := idents n #["implementation", "Step.done", "written"] | return
  let #[known, error, failed] := idents n #["Callee0.written", "Callee1.implementation", "failed"] | return
  let both := mkIdent `_root_.Vergo.Outcome.bind
  let #[range, syntax_, rangeClone, syntaxClone] := idents n
    #["Callee1.Callee1.implementation", "Callee1.Callee0.implementation", "Callee1.Callee1.Callee0.implementation",
      "Callee1.Callee0.Callee0.implementation"] | return
  let clone (same clone : Ident) : CommandElabM Syntax := `(command|
    theorem $same (s : Text) : $clone s = .done s := by
      rw [$clone:ident]
      split
      · next e => rw [show s = [] by simpa using e]
      · rw [if_pos ⟨by omega, by omega⟩])
  let #[same1, same2] := idents n #["range_clone", "syntax_clone"] | return
  linkFunction #[← clone same1 rangeClone, ← clone same2 syntaxClone, ← `(command|
    theorem $failed (s : Text) (e : Int) (h : e = 1 ∨ e = 2) : $error s e = .done true := by
      cases h <;> (subst e; simp [$error:ident, $range:ident, $syntax_:ident, $same1:ident, $same2:ident, $both:ident])), ← `(command|
    theorem $written_ (s : Text) (h : (s.length : Int) ≤ 9223372036854775807) (f : Nat) (hf : s.length < f) :
        $impl s f = $done (number s) (decide (problem s ≠ 0)) := by
      rw [$impl:ident, $known:ident s h f hf]
      have codes := (atoi_known s).1
      by_cases e : problem s = 0
      · simp [e, $bind:ident, $(mkIdent (`_root_ ++ n ++ `ran0)):ident]
      · have e' := $failed s (problem s) (by omega)
        simp [e, e', $bind:ident, $bindOr:ident, $(mkIdent (`_root_ ++ n ++ `ran0)):ident])]

/-- Show that the function `n` in a model is strconv.ParseInt for base 10. -/
elab "link_parseint " n:ident : command => do
  let n := n.getId
  linkInt (n ++ `Callee0 ++ `Callee0) (n ++ `Callee0)
  linkOuter n

/-- Show that the function `n` in a model is strconv.Atoi. -/
elab "link_atoi " n:ident : command => do
  let n := n.getId
  let i := n ++ `Callee0
  linkInt (i ++ `Callee0 ++ `Callee0) (i ++ `Callee0)
  let #[impl, entry, run, step, next, done, panic, ran, exhausted, parse, written_, known] := idents i
    #["implementation", "entry", "run", "step", "Step.next", "Step.done", "Step.panic", "ran0", "Step.exhausted", "Callee0.implementation", "written", "Callee0.written"] | return
  linkFunction #[← `(command|
    theorem $written_ (s : Text) (h : (s.length : Int) ≤ 9223372036854775807) (f : Nat) (hf : s.length < f) :
        $impl s f = $done (number s) (problem s) := by
      refine atoi $next $done $panic ($bind:ident ($ran ($parse s f)) (fun b => $done b.1 b.2) $panic $exhausted) (run := $run s f)
        ?_ ?_ (fun g => match ($entry s f) with | $next a b c d => $run s f g a b c d | other => other) ?_ ?_ ?_ f hf
      · intro g s0 s1 s2 s3 t0 t1 t2 t3 h
        have h : $step s f s0 s1 s2 s3 = _ := h
        rw [$run:ident, h]
      · intro g s0 s1 s2 s3 r e h
        have h : $step s f s0 s1 s2 s3 = _ := h
        rw [$run:ident, h]
      · intro g r e h
        have h : $entry s f = _ := h
        simp only [h]
      · intro g t0 t1 t2 t3 h
        have h : $entry s f = _ := h
        simp only [h]
      · rw [$known:ident s h f hf]; rfl)]
  linkOuter n

end RuleAtoi
