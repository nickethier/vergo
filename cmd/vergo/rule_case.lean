import RuleRune

/- What strings.ToLower and strings.ToUpper return.

   Go looks at each byte of a string. If all of them are ASCII, it replaces each
   letter. Otherwise it calls strings.Map, which replaces whole characters with
   the help of a table with some hundred rows. The result is `change`, which
   says no more about characters outside ASCII than how they were replaced. This is proved
   here once, for a copy of each function as Vergo models it, and for any table.
   strings.Map asks for four bytes more than the string has, and panics if an
   int cannot hold their number. A proof of a rule has to show that this does not
   happen, or that the string is ASCII. -/
namespace RuleCase
open Lean Meta Elab Tactic RuleArithmetic RuleText RuleRune

theorem wrap (x : Int) (h : -9223372036854775808 ≤ x ∧ x < 9223372036854775808) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
theorem wrap32 (x : Int) (h : -2147483648 ≤ x ∧ x < 2147483648) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]

/-! ### The functions, as Vergo models them -/

section
variable {S : Type}

/-- One pass of the search for the row of a character. -/
def searchStep (lo hi : Int → BitVec 32) (n : Nat) (next : Int → Int → S) (done : Int → S) (panic : S) (r_ s0 s1 : Int) : S :=
  (if s0 < s1 then (if 0 ≤ (BitVec.ofNat 64 (((BitVec.ofInt 64 (BitVec.ofInt 64 (s0 + s1)).toInt) : BitVec 64) >>> (1 : Nat)).toNat).toInt ∧
    (BitVec.ofNat 64 (((BitVec.ofInt 64 (BitVec.ofInt 64 (s0 + s1)).toInt) : BitVec 64) >>> (1 : Nat)).toNat).toInt < ((List.replicate n 0 : List
    (BitVec 8)).length : Int) then (if (BitVec.ofNat 32 (lo (BitVec.ofNat 64 (((BitVec.ofInt 64 (BitVec.ofInt 64 (s0 + s1)).toInt) : BitVec 64)
    >>> (1 : Nat)).toNat).toInt).toNat).toInt ≤ r_ then (if r_ ≤ (BitVec.ofNat 32 (hi (BitVec.ofNat 64 (((BitVec.ofInt 64 (BitVec.ofInt 64 (s0 +
    s1)).toInt) : BitVec 64) >>> (1 : Nat)).toNat).toInt).toNat).toInt then (done (BitVec.ofNat 64 (((BitVec.ofInt 64 (BitVec.ofInt 64 (s0 +
    s1)).toInt) : BitVec 64) >>> (1 : Nat)).toNat).toInt) else (if r_ < (BitVec.ofNat 32 (lo (BitVec.ofNat 64 (((BitVec.ofInt 64 (BitVec.ofInt 64
    (s0 + s1)).toInt) : BitVec 64) >>> (1 : Nat)).toNat).toInt).toNat).toInt then (next s0 (BitVec.ofNat 64 (((BitVec.ofInt 64 (BitVec.ofInt 64 (s0 +
    s1)).toInt) : BitVec 64) >>> (1 : Nat)).toNat).toInt) else (next (BitVec.ofInt 64 (1 + (BitVec.ofNat 64 (((BitVec.ofInt 64 (BitVec.ofInt 64 (s0 +
    s1)).toInt) : BitVec 64) >>> (1 : Nat)).toNat).toInt)).toInt s1))) else (if r_ < (BitVec.ofNat 32 (lo (BitVec.ofNat 64 (((BitVec.ofInt 64
    (BitVec.ofInt 64 (s0 + s1)).toInt) : BitVec 64) >>> (1 : Nat)).toNat).toInt).toNat).toInt then (next s0 (BitVec.ofNat 64 (((BitVec.ofInt 64
    (BitVec.ofInt 64 (s0 + s1)).toInt) : BitVec 64) >>> (1 : Nat)).toNat).toInt) else (next (BitVec.ofInt 64 (1 + (BitVec.ofNat 64 (((BitVec.ofInt 64
    (BitVec.ofInt 64 (s0 + s1)).toInt) : BitVec 64) >>> (1 : Nat)).toNat).toInt)).toInt s1))) else panic) else (done (-1)))

/-- How a row changes a character. -/
def convert (base : Int → BitVec 32) (delta : Int → Int) (n : Nat) (bit : BitVec 64) (done : Int → S) (panic : S) (r cr : Int) : S :=
  (if 0 ≤ cr ∧ cr < ((List.replicate n 0 : List (BitVec 8)).length : Int) then (if (delta cr) > (1114111 : Int) then (if 0 ≤ cr ∧ cr <
    ((List.replicate n 0 : List (BitVec 8)).length : Int) then (if 0 ≤ cr ∧ cr < ((List.replicate n 0 : List (BitVec 8)).length : Int) then (done
    (BitVec.ofInt 32 ((BitVec.ofNat 32 (base cr).toNat).toInt + ((BitVec.ofInt 32 ((BitVec.ofInt 32 (BitVec.ofInt 32 (r - (BitVec.ofNat 32 (base
    cr).toNat).toInt)).toInt) &&& (~~~(BitVec.ofInt 32 (1 : Int)))).toInt) ||| (BitVec.ofInt 32 (BitVec.ofInt 32 (bit &&&
    (BitVec.ofInt 64 1)).toInt).toInt)).toInt)).toInt) else panic) else panic) else (done (BitVec.ofInt 32 (r + (delta cr))).toInt)) else panic)

/-- The model of utf8.AppendRune for characters outside ASCII. -/
def goOther (p : Text) (r : Int) : Text :=
  (if (BitVec.ofInt 32 r) ≤ 2047 then (p ++ ([(192 ||| (BitVec.ofInt 8 ((r : Int) >>> (min (6 : BitVec 64).toNat 32 : Nat)))), (128 ||| ((BitVec.ofInt
    8 r) &&& 63))] : List (BitVec 8))) else (if (BitVec.ofInt 32 r) < 55296 then (p ++ ([(224 ||| (BitVec.ofInt 8 ((r : Int) >>> (min (12 : BitVec
    64).toNat 32 : Nat)))), (128 ||| ((BitVec.ofInt 8 ((r : Int) >>> (min (6 : BitVec 64).toNat 32 : Nat))) &&& 63)), (128 ||| ((BitVec.ofInt 8 r) &&&
    63))] : List (BitVec 8))) else (if 57343 < (BitVec.ofInt 32 r) then (if (BitVec.ofInt 32 r) ≤ 65535 then (p ++ ([(224 ||| (BitVec.ofInt 8 ((r :
    Int) >>> (min (12 : BitVec 64).toNat 32 : Nat)))), (128 ||| ((BitVec.ofInt 8 ((r : Int) >>> (min (6 : BitVec 64).toNat 32 : Nat))) &&& 63)), (128
    ||| ((BitVec.ofInt 8 r) &&& 63))] : List (BitVec 8))) else (if (BitVec.ofInt 32 r) > 65535 then (if (BitVec.ofInt 32 r) ≤ 1114111 then (p ++
    ([(240 ||| (BitVec.ofInt 8 ((r : Int) >>> (min (18 : BitVec 64).toNat 32 : Nat)))), (128 ||| ((BitVec.ofInt 8 ((r : Int) >>> (min (12 : BitVec
    64).toNat 32 : Nat))) &&& 63)), (128 ||| ((BitVec.ofInt 8 ((r : Int) >>> (min (6 : BitVec 64).toNat 32 : Nat))) &&& 63)), (128 ||| ((BitVec.ofInt
    8 r) &&& 63))] : List (BitVec 8))) else (p ++ ([239, 191, 189] : List (BitVec 8)))) else (p ++ ([239, 191, 189] : List (BitVec 8))))) else (if
    (BitVec.ofInt 32 r) > 65535 then (if (BitVec.ofInt 32 r) ≤ 1114111 then (p ++ ([(240 ||| (BitVec.ofInt 8 ((r : Int) >>> (min (18 : BitVec
    64).toNat 32 : Nat)))), (128 ||| ((BitVec.ofInt 8 ((r : Int) >>> (min (12 : BitVec 64).toNat 32 : Nat))) &&& 63)), (128 ||| ((BitVec.ofInt 8 ((r :
    Int) >>> (min (6 : BitVec 64).toNat 32 : Nat))) &&& 63)), (128 ||| ((BitVec.ofInt 8 r) &&& 63))] : List (BitVec 8))) else (p ++ ([239, 191, 189] :
    List (BitVec 8)))) else (p ++ ([239, 191, 189] : List (BitVec 8)))))))

/-- The model of utf8.AppendRune. -/
def goAdd (p : Text) (r : Int) : Text :=
  (if (BitVec.ofInt 32 r) ≤ 127 then (p ++ ([(BitVec.ofInt 8 r)] : List (BitVec 8))) else (goOther p r))

/-- The model of utf8.RuneLen. -/
def goLen (r : Int) : Int :=
  (if r < (0 : Int) then (-1) else (if r ≤ (127 : Int) then 1 else (if r ≤ (2047 : Int) then 2 else (if (55296 : Int) ≤ r then (if r ≤ (57343 : Int)
    then (-1) else (if r ≤ (65535 : Int) then 3 else (if r ≤ (1114111 : Int) then 4 else (-1)))) else (if r ≤ (65535 : Int) then 3 else (if r ≤
    (1114111 : Int) then 4 else (-1)))))))

variable (next : Bool → Text → Int → Text → S) (done : Text → S) (panic : S)

/-- How strings.Map starts its result: with the characters before the first one
that changes, and what this one becomes. -/
def goStart (s_ : Text) (s2 c w : Int) : S :=
  (if (BitVec.ofInt 64 (4 + (s_.length : Int))).toInt < 0 then panic else (if 0 ≤ 0 ∧ 0 ≤ s2 ∧ s2 ≤ (s_.length : Int) then (if c ≥ (0 : Int) then (if
    0 ≤ (BitVec.ofInt 64 (s2 + w)).toInt ∧ (BitVec.ofInt 64 (s2 + w)).toInt ≤ (s_.length : Int) ∧ (s_.length : Int) ≤ (s_.length : Int) then (if
    ((BitVec.ofInt 64 ((BitVec.ofInt 64 0) ||| (BitVec.ofInt 64 (BitVec.ofInt 64 (4 + (s_.length : Int))).toInt)).toInt) ||| (BitVec.ofInt 64 ((goAdd
    (([] : List (BitVec 8)) ++ ((s_.take (Int.toNat s2)).drop (Int.toNat 0))) c).length : Int))).toInt = 0 then (done ((s_.take (Int.toNat
    (s_.length : Int))).drop (Int.toNat (BitVec.ofInt 64 (s2 + w)).toInt))) else (next true (goAdd (([] : List (BitVec 8)) ++ ((s_.take (Int.toNat
    s2)).drop (Int.toNat 0))) c) 0 ((s_.take (Int.toNat (s_.length : Int))).drop (Int.toNat (BitVec.ofInt 64 (s2 + w)).toInt)))) else panic) else (if
    0 ≤ (BitVec.ofInt 64 (s2 + w)).toInt ∧ (BitVec.ofInt 64 (s2 + w)).toInt ≤ (s_.length : Int) ∧ (s_.length : Int) ≤ (s_.length : Int) then (if
    ((BitVec.ofInt 64 ((BitVec.ofInt 64 0) ||| (BitVec.ofInt 64 (BitVec.ofInt 64 (4 + (s_.length : Int))).toInt)).toInt) ||| (BitVec.ofInt 64 ((([] :
    List (BitVec 8)) ++ ((s_.take (Int.toNat s2)).drop (Int.toNat 0))).length : Int))).toInt = 0 then (done ((s_.take (Int.toNat (s_.length :
    Int))).drop (Int.toNat (BitVec.ofInt 64 (s2 + w)).toInt))) else (next true (([] : List (BitVec 8)) ++ ((s_.take (Int.toNat s2)).drop (Int.toNat
    0))) 0 ((s_.take (Int.toNat (s_.length : Int))).drop (Int.toNat (BitVec.ofInt 64 (s2 + w)).toInt)))) else panic)) else panic))

/-- What it does with a character that changes, or that may be a byte that is not
part of one. -/
def goChange (decoded : Text → (Int × Int → S) → S) (s_ : Text) (s2 c : Int) : S :=
  (if (runeAt s_ s2) = (65533 : Int) then (if 0 ≤ s2 ∧ s2 ≤ (s_.length : Int) ∧ (s_.length : Int) ≤ (s_.length : Int) then (decoded ((s_.take
    (Int.toNat (s_.length : Int))).drop (Int.toNat s2)) (fun b => (if b.2 ≠ 1 then (if c = b.1 then (next false ([] : List (BitVec 8)) (nextOffset s_
    s2) ([] : List (BitVec 8))) else (goStart next done panic s_ s2 c b.2)) else (goStart next done panic s_ s2 c b.2)))) else panic) else (goStart
    next done panic s_ s2 c (goLen (runeAt s_ s2))))

/-- One pass of the two loops of strings.Map. -/
def mapStep (call : Int → (Int → S) → S) (decoded : Text → (Int × Int → S) → S) (s_ : Text) (s0 : Bool) (s1 : Text) (s2 : Int) (s3 : Text) : S :=
  (if s0 then (if s2 < (s3.length : Int) then (call (runeAt s3 s2) (fun c => (if c ≥ (0 : Int) then (if c < (128 : Int) then (next true (s1 ++
    ([(BitVec.ofInt 8 c)] : List (BitVec 8))) (nextOffset s3 s2) s3) else (next true (goAdd s1 c) (nextOffset s3 s2) s3)) else (next true s1
    (nextOffset s3 s2) s3)))) else (done s1)) else (if s2 < (s_.length : Int) then (call (runeAt s_ s2) (fun c => (if c = (runeAt s_ s2) then (if
    (runeAt s_ s2) ≠ (65533 : Int) then (next false ([] : List (BitVec 8)) (nextOffset s_ s2) ([] : List (BitVec 8))) else (goChange next done panic
    decoded s_ s2 c)) else (goChange next done panic decoded s_ s2 c)))) else (if ((BitVec.ofInt 64 0) ||| (BitVec.ofInt 64 (([] : List (BitVec
    8)).length : Int))).toInt = 0 then (done s_) else (next true ([] : List (BitVec 8)) 0 s_))))

end

/-- One pass of the two loops of strings.ToLower or strings.ToUpper, which change
the letters from a to z. -/
def caseStep {S : Type} (a z : BitVec 8) (shift : BitVec 8 → BitVec 8) (next : Bool → Bool → Int → Text → Int → S) (done : Text → S) (panic : S)
    (call : Text → (Text → S) → S) (s_ : Text) (s0 s1 : Bool) (s2 : Int) (s3 : Text) (s4 : Int) : S :=
  (if s0 then (if s4 < (s_.length : Int) then (if 0 ≤ s4 ∧ s4 < (s_.length : Int) then (if a ≤ ((s_[s4.toNat]?).getD 0) then (if
    ((s_[s4.toNat]?).getD 0) ≤ z then (if s2 < s4 then (if 0 ≤ s2 ∧ s2 ≤ s4 ∧ s4 ≤ (s_.length : Int) then (next true false (BitVec.ofInt 64 (1 +
    s4)).toInt ((s3 ++ ((s_.take (Int.toNat s4)).drop (Int.toNat s2))) ++ ([(shift ((s_[s4.toNat]?).getD 0))] : List (BitVec 8))) (BitVec.ofInt 64 (1 +
    s4)).toInt) else panic) else (next true false (BitVec.ofInt 64 (1 + s4)).toInt (s3 ++ ([(shift ((s_[s4.toNat]?).getD 0))] : List (BitVec 8)))
    (BitVec.ofInt 64 (1 + s4)).toInt)) else (next true false s2 s3 (BitVec.ofInt 64 (1 + s4)).toInt)) else (next true false s2 s3 (BitVec.ofInt 64 (1
    + s4)).toInt)) else panic) else (if s2 < (s_.length : Int) then (if 0 ≤ s2 ∧ s2 ≤ (s_.length : Int) ∧ (s_.length : Int) ≤ (s_.length : Int) then
    (done (s3 ++ ((s_.take (Int.toNat (s_.length : Int))).drop (Int.toNat s2)))) else panic) else (done s3))) else (if s2 < (s_.length : Int) then (if
    0 ≤ s2 ∧ s2 < (s_.length : Int) then (if ((s_[s2.toNat]?).getD 0) ≥ 128 then (if false then (if s1 then (next true false 0 ([] : List (BitVec 8))
    0) else (done s_)) else (call s_ (fun bound0 => (done bound0)))) else (if s1 then (next false true (BitVec.ofInt 64 (1 + s2)).toInt ([] : List
    (BitVec 8)) 0) else (if a ≤ ((s_[s2.toNat]?).getD 0) then (next false (decide (((s_[s2.toNat]?).getD 0) ≤ z)) (BitVec.ofInt 64 (1 + s2)).toInt
    ([] : List (BitVec 8)) 0) else (next false false (BitVec.ofInt 64 (1 + s2)).toInt ([] : List (BitVec 8)) 0)))) else panic) else (if true then (if
    s1 then (next true false 0 ([] : List (BitVec 8)) 0) else (done s_)) else (call s_ (fun bound1 => (done bound1))))))

/-! ### The search in Go's table -/

section
variable (lo hi base : Int → BitVec 32) (delta : Int → Int) (n : Nat) (bit : BitVec 64)

/-- A number in the table. -/
def num (x : BitVec 32) : Int := (BitVec.ofNat 32 x.toNat).toInt

/-- The row for a character, or -1. -/
def find (r : Int) : Nat → Nat → Nat → Int
  | 0, _, _ => -1
  | k + 1, a, b =>
    if a < b then
      (if num (lo ((a + b) / 2 : Nat)) ≤ r then (if r ≤ num (hi ((a + b) / 2 : Nat)) then ((a + b) / 2 : Nat) else find r k ((a + b) / 2 + 1) b) else find r k a ((a + b) / 2))
    else -1

theorem find_row (r : Int) (k a b : Nat) (h : b ≤ n) :
    find lo hi r k a b = -1 ∨ ∃ i : Nat, i < n ∧ find lo hi r k a b = i ∧ num (lo i) ≤ r ∧ r ≤ num (hi i) := by
  induction k generalizing a b with
  | zero => exact .inl rfl
  | succ k ih =>
    unfold find
    by_cases c : a < b
    · rw [if_pos c]
      by_cases p : num (lo ((a + b) / 2 : Nat)) ≤ r
      · rw [if_pos p]
        by_cases q : r ≤ num (hi ((a + b) / 2 : Nat))
        · rw [if_pos q]; exact .inr ⟨(a + b) / 2, by omega, rfl, p, q⟩
        · rw [if_neg q]; exact ih _ _ h
      · rw [if_neg p]; exact ih _ _ (by omega)
    · rw [if_neg c]; exact .inl rfl

theorem middle (a b : Nat) (h : a + b < 9223372036854775808) :
    (BitVec.ofNat 64 (((BitVec.ofInt 64 (BitVec.ofInt 64 ((a : Int) + b)).toInt) : BitVec 64) >>> (1 : Nat)).toNat).toInt = ((a + b) / 2 : Nat) := by
  rw [wrap _ (by omega), show (a : Int) + b = ((a + b : Nat) : Int) by omega, BitVec.ofInt_natCast]
  have e : ((BitVec.ofNat 64 (a + b)) >>> 1).toNat = (a + b) / 2 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  rw [e, BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

variable {S : Type} (next : Int → Int → S) (done : Int → S) (panic : S)

theorem search (small : n < 1000000) (r : Int) {run : Nat → Int → Int → S}
    (goes : ∀ f s0 s1 t0 t1, searchStep lo hi n next done panic r s0 s1 = next t0 t1 → run (f + 1) s0 s1 = run f t0 t1)
    (ends : ∀ f s0 s1 x, searchStep lo hi n next done panic r s0 s1 = done x → run (f + 1) s0 s1 = done x)
    (k a b : Nat) (h : b ≤ n) (size : b ≤ a + k) (f : Nat) (hf : k < f) : run f a b = done (find lo hi r k a b) := by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  induction k generalizing a b f with
  | zero => exact ends _ _ _ _ (by rw [searchStep, if_neg (by omega)]; rfl)
  | succ k ih =>
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    by_cases c : a < b
    · have m := middle a b (by omega)
      have fold : ∀ x : BitVec 32, (BitVec.ofNat 32 x.toNat).toInt = num x := fun _ => rfl
      have low : ((a : Int) < b) := by omega
      have row : (0 : Int) ≤ ((a + b) / 2 : Nat) ∧ (((a + b) / 2 : Nat) : Int) < ((List.replicate n 0 : List (BitVec 8)).length : Int) := by
        rw [List.length_replicate]; omega
      have w : (BitVec.ofInt 64 (1 + (((a + b) / 2 : Nat) : Int))).toInt = (((a + b) / 2 + 1 : Nat) : Int) := by rw [wrap _ (by omega)]; omega
      unfold find
      rw [if_pos c]
      by_cases p : num (lo ((a + b) / 2 : Nat)) ≤ r
      · rw [if_pos p]
        by_cases q : r ≤ num (hi ((a + b) / 2 : Nat))
        · rw [if_pos q]
          refine ends _ _ _ _ ?_
          rw [searchStep, if_pos low]; simp only [m, fold]
          rw [if_pos row, if_pos p, if_pos q]
        · rw [if_neg q]
          refine (goes _ _ _ (((a + b) / 2 + 1 : Nat) : Int) b ?_).trans (ih _ _ h (by omega) f (by omega))
          rw [searchStep, if_pos low]; simp only [m, w, fold]
          rw [if_pos row, if_pos p, if_neg q, if_neg (show ¬ r < num (lo ((a + b) / 2 : Nat)) by omega)]
      · rw [if_neg p]
        refine (goes _ _ _ a (((a + b) / 2 : Nat) : Int) ?_).trans (ih _ _ (by omega) (by omega) f (by omega))
        rw [searchStep, if_pos low]; simp only [m, w, fold]
        rw [if_pos row, if_neg p, if_pos (show r < num (lo ((a + b) / 2 : Nat)) by omega)]
    · unfold find
      rw [if_neg c]
      exact ends _ _ _ _ (by rw [searchStep, if_neg (by omega)])

theorem convert_eq (r : Int) (i : Nat) (h : i < n) : convert base delta n bit done panic r i = done (convert base delta n bit id 0 r i) := by
  have row : (0 : Int) ≤ i ∧ (i : Int) < ((List.replicate n 0 : List (BitVec 8)).length : Int) := by rw [List.length_replicate]; omega
  unfold convert
  simp only [if_pos row]
  by_cases c : delta i > 1114111
  · rw [if_pos c, if_pos c]; rfl
  · rw [if_neg c, if_neg c]; rfl

/-- What the table makes of a character. -/
def tabled (r : Int) : Int := if find lo hi r n 0 n = -1 then r else convert base delta n bit id 0 r (find lo hi r n 0 n)

/-- The models of unicode.ToLower and unicode.ToUpper. -/
def goCase (a z : Int) (shift : Int → Int) (done : Int → S) (call : Int → (Int → S) → S) (r : Int) : S :=
  (if r ≤ (127 : Int) then (if a ≤ r then (if r ≤ z then (done (shift r)) else (done r)) else (done r)) else (call r (fun c => (done c))))

/-- What becomes of a character. -/
def runes (a z : Int) (shift : Int → Int) (r : Int) : Int :=
  goCase a z shift id (fun r k => k (tabled lo hi base delta n bit r)) r

theorem goCase_eq (a z : Int) (shift : Int → Int) (call : Int → (Int → S) → S) (r : Int)
    (c : ∀ k, call r k = k (tabled lo hi base delta n bit r)) : goCase a z shift done call r = done (runes lo hi base delta n bit a z shift r) := by
  unfold runes goCase
  by_cases h1 : r ≤ 127
  · rw [if_pos h1, if_pos h1]
    by_cases h2 : a ≤ r
    · rw [if_pos h2, if_pos h2]
      by_cases h3 : r ≤ z
      · rw [if_pos h3, if_pos h3]; rfl
      · rw [if_neg h3, if_neg h3]; rfl
    · rw [if_neg h2, if_neg h2]; rfl
  · rw [if_neg h1, if_neg h1, c]; rfl

/-! ### No letter from a to z is left -/

/-- A row changes no character outside ASCII to one from a to z. -/
def fine (a z : Int) (lo hi base : BitVec 32) (delta : Int) : Bool :=
  decide (num hi ≤ 1114111 ∧ if delta > 1114111 then 128 ≤ num base ∧ num base ≤ num lo else
    -1114111 ≤ delta ∧ (num hi < 128 ∨ z < num lo + delta ∨ num hi + delta < a))

/-- The same for all rows. Lean's kernel evaluates this. The last rows can be
missing in the lists. They have the other values. -/
def allFine (a z : Int) (l h b : BitVec 32) (d : Int) : Nat → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) → List Int → Bool
  | 0, _, _, _, _ => true
  | n + 1, ls, hs, bs, ds => fine a z (ls.headD l) (hs.headD h) (bs.headD b) (ds.headD d) && allFine a z l h b d n ls.tail hs.tail bs.tail ds.tail

theorem head_tail {α : Type} (l : List α) (d : α) : l.headD d = (l[0]?).getD d ∧ ∀ i : Nat, (l.tail[i]?).getD d = (l[i + 1]?).getD d := by
  cases l <;> simp
theorem all_fine {a z : Int} {l h b : BitVec 32} {d : Int} {n : Nat} {ls hs bs : List (BitVec 32)} {ds : List Int}
    (all : allFine a z l h b d n ls hs bs ds = true) {i : Nat} (k : i < n) :
    fine a z ((ls[i]?).getD l) ((hs[i]?).getD h) ((bs[i]?).getD b) ((ds[i]?).getD d) = true := by
  induction n generalizing ls hs bs ds i with
  | zero => omega
  | succ n ih =>
    simp only [allFine, Bool.and_eq_true] at all
    cases i with
    | zero => have := all.1; rwa [(head_tail ls l).1, (head_tail hs h).1, (head_tail bs b).1, (head_tail ds d).1] at this
    | succ i => have := ih all.2 (i := i) (by omega); rwa [(head_tail ls l).2, (head_tail hs h).2, (head_tail bs b).2, (head_tail ds d).2] at this

theorem in_table {α : Type} (l : List α) (d : α) (i : Nat) : (if (i : Int) < 0 then d else (l[(i : Int).toNat]?).getD d) = (l[i]?).getD d := by
  rw [if_neg (by omega), Int.toNat_natCast]

/-- Whether a function on characters leaves no letter from a to z. -/
def Good (a z : Int) (M : Int → Int) : Prop := ∀ r : Nat, r ≤ 1114111 → (M r < a ∨ z < M r) ∧ M r < 2147483648

theorem small_or (x y : BitVec 32) (hx : x.toNat < 2 ^ 22) (hy : y.toNat < 2 ^ 22) : 0 ≤ (x ||| y).toInt ∧ (x ||| y).toInt < 2 ^ 22 := by
  have h : (x ||| y).toNat < 2 ^ 22 := by rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow hx hy
  rw [BitVec.toInt_eq_toNat_of_lt (by omega)]; omega

theorem runes_good (a z : Int) (shift : Int → Int) (letters : 0 ≤ a ∧ z < 128) (hs : ∀ r, a ≤ r → r ≤ z → (shift r < a ∨ z < shift r) ∧ shift r < 2147483648)
    (hb : bit = 0 ∨ bit = 1) (all : ∀ i : Nat, i < n → fine a z (lo i) (hi i) (base i) (delta i) = true) : Good a z (runes lo hi base delta n bit a z shift) := by
  intro r hr
  unfold runes goCase
  by_cases h1 : (r : Int) ≤ 127
  · rw [if_pos h1]
    by_cases h2 : a ≤ r
    · rw [if_pos h2]
      by_cases h3 : r ≤ z
      · rw [if_pos h3]; exact hs _ h2 h3
      · rw [if_neg h3]; exact ⟨.inr (by simp only [id]; omega), by simp only [id]; omega⟩
    · rw [if_neg h2]; exact ⟨.inl (by simp only [id]; omega), by simp only [id]; omega⟩
  · rw [if_neg h1]
    show (tabled lo hi base delta n bit r < a ∨ z < tabled lo hi base delta n bit r) ∧ tabled lo hi base delta n bit r < 2147483648
    unfold tabled
    rcases find_row lo hi n r n 0 n (Nat.le_refl _) with e | ⟨i, hi', e, low, high⟩
    · rw [if_pos e]; omega
    · rw [e, if_neg (by omega)]
      have ok := of_decide_eq_true (all i hi')
      have row : (0 : Int) ≤ i ∧ (i : Int) < ((List.replicate n 0 : List (BitVec 8)).length : Int) := by rw [List.length_replicate]; omega
      unfold convert
      simp only [if_pos row, id]
      by_cases c : delta i > 1114111
      · rw [if_pos c]
        rw [if_pos c] at ok
        simp only [show (BitVec.ofNat 32 (base i).toNat).toInt = num (base i) from rfl, BitVec.ofInt_toInt]
        generalize num (base i) = b at *
        have le : (BitVec.ofInt 32 (r - b) &&& ~~~(BitVec.ofInt 32 1)).toNat < 2 ^ 22 := by
          rw [BitVec.toNat_and]
          refine Nat.lt_of_le_of_lt Nat.and_le_left ?_
          rw [BitVec.toNat_ofInt]; omega
        have last : ∀ y : BitVec 32, y = 0 ∨ y = 1 → y.toNat < 2 ^ 22 := by rintro y (rfl | rfl) <;> decide
        have x := small_or _ (BitVec.ofInt 32 (bit &&& BitVec.ofInt 64 1).toInt) le (last _ (by rcases hb with rfl | rfl; exact .inl rfl; exact .inr rfl))
        generalize BitVec.toInt (_ ||| _) = y at *
        rw [wrap32 _ (by omega)]; omega
      · rw [if_neg c]
        rw [if_neg c] at ok
        rw [wrap32 _ (by omega)]; omega
end

/-! ### strings.Map -/

theorem other_append (p : Text) (r : Int) : goOther p r = p ++ goOther [] r := by
  unfold goOther
  repeat' split
  all_goals rfl
theorem add_append (p : Text) (r : Int) : goAdd p r = p ++ goAdd [] r := by
  unfold goAdd
  split
  · rfl
  · exact other_append p r

theorem other_size (r : Int) : 1 ≤ (goOther [] r).length ∧ (goOther [] r).length ≤ 4 := by
  unfold goOther
  repeat' split
  all_goals (simp only [List.nil_append, List.length_cons, List.length_nil]; omega)
theorem add_size (r : Int) : 1 ≤ (goAdd [] r).length ∧ (goAdd [] r).length ≤ 4 := by
  unfold goAdd
  split
  · simp only [List.nil_append, List.length_cons, List.length_nil]; omega
  · exact other_size r

theorem high_or (c x : BitVec 8) (h : 128 ≤ c.toNat) : 128 ≤ (c ||| x).toNat := by
  rw [BitVec.toNat_or]; exact Nat.le_trans h Nat.left_le_or
theorem other_bytes (r : Int) : ∀ b ∈ goOther [] r, 128 ≤ b.toNat := by
  unfold goOther
  repeat' split
  all_goals
    intro b hb
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    repeat first
      | (rcases hb with hb | hb; · subst hb; first | decide | exact high_or _ _ (by decide))
      | (subst hb; first | decide | exact high_or _ _ (by decide))
theorem add_small (r : Int) (h : 0 ≤ r ∧ r < 128) : goAdd [] r = [BitVec.ofInt 8 r] ∧ (BitVec.ofInt 8 r).toNat = r.toNat := by
  have e : (BitVec.ofInt 32 r).toNat = r.toNat := by rw [BitVec.toNat_ofInt]; omega
  refine ⟨?_, by rw [BitVec.toNat_ofInt]; omega⟩
  unfold goAdd
  rw [if_pos (by rw [BitVec.le_def, e]; show r.toNat ≤ 127; omega)]; rfl
theorem add_large (r : Int) (h : 128 ≤ r ∧ r < 2147483648) : ∀ b ∈ goAdd [] r, 128 ≤ b.toNat := by
  have e : (BitVec.ofInt 32 r).toNat = r.toNat := by rw [BitVec.toNat_ofInt]; omega
  unfold goAdd
  rw [if_neg (by rw [BitVec.le_def, e]; show ¬ r.toNat ≤ 127; omega)]
  exact other_bytes r

/-- Go's utf8.RuneLen is the number of bytes that it read. -/
theorem len_cases (r : Int) (n : Int) (h : (0 ≤ r ∧ r ≤ 127 ∧ n = 1) ∨ (128 ≤ r ∧ r ≤ 2047 ∧ n = 2) ∨
    (2048 ≤ r ∧ r ≤ 65535 ∧ (r < 55296 ∨ 57343 < r) ∧ n = 3) ∨ (65536 ≤ r ∧ r ≤ 1114111 ∧ n = 4)) : goLen r = n := by
  unfold goLen
  repeat' split
  all_goals omega
theorem len_eq (s : Text) (h : 0 < s.length) (known : (decode s).1 ≠ 65533) : goLen ((decode s).1 : Int) = (decode s).2 := by
  have e := decode_nth s h
  have top := (decode_size s h).2.2.2
  have l0 := nth_lt s 0
  generalize decode s = d at *
  generalize nth s 0 = a at *
  generalize nth s 1 = b at *
  generalize nth s 2 = c at *
  generalize nth s 3 = x at *
  have big : 240 ≤ a ∧ a ≤ 244 ∧ (a ≠ 240 ∨ b ≥ 144) ∧ 128 ≤ b ∧ b < 192 → 65536 ≤ a % 8 * 262144 + b % 64 * 4096 := by
    clear e top known; omega
  apply len_cases
  split at e
  · subst e; exact .inl (by dsimp only at *; omega)
  split at e
  · subst e; exact .inr (.inl (by dsimp only at *; omega))
  split at e
  · subst e; exact .inr (.inr (.inl (by dsimp only at *; clear big; omega)))
  split at e
  · subst e; rename_i q; have big := big (by omega); exact .inr (.inr (.inr (by dsimp only at *; clear q; omega)))
  · subst e; exact absurd rfl known

/-- All bytes of a character outside ASCII are outside ASCII. -/
theorem decoded_bytes (s : Text) (h : 0 < s.length) (known : (decode s).1 ≠ 65533 ∨ (decode s).2 ≠ 1) (large : 128 ≤ (decode s).1) :
    ∀ b ∈ s.take (decode s).2, 128 ≤ b.toNat := by
  intro b hb
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hb
  rw [List.length_take] at hi
  have e : b.toNat = nth s i := by rw [← e, List.getElem_take, nth, List.getElem?_eq_getElem (by omega)]; rfl
  rw [e]
  rw [decode_nth s h] at hi known large
  split at hi
  · rename_i q; rw [if_pos q] at large; simp only [] at large; omega
  rename_i q1; rw [if_neg q1] at known
  split at hi
  · rename_i q; simp only [] at hi
    match i with
    | 0 => omega
    | 1 => omega
    | i + 2 => omega
  rename_i q2; rw [if_neg q2] at known
  split at hi
  · rename_i q; simp only [] at hi
    match i with
    | 0 => omega
    | 1 => omega
    | 2 => omega
    | i + 3 => omega
  rename_i q3; rw [if_neg q3] at known
  split at hi
  · rename_i q; simp only [] at hi
    match i with
    | 0 => omega
    | 1 => omega
    | 2 => omega
    | 3 => omega
    | i + 4 => omega
  · rename_i q4; rw [if_neg q4] at known; simp at known

section
variable (M : Int → Int)

/-- The bytes of what a character becomes. A negative number is no character. -/
def emit (r : Int) : Text := if M r ≥ 0 then goAdd [] (M r) else []

/-- Replaces each character. -/
def replaced : Nat → Text → Text
  | 0, _ => []
  | k + 1, s => if s.length = 0 then [] else emit M (decode s).1 ++ replaced k (s.drop (decode s).2)

/-- Keeps the characters before the first one that changes. -/
def mapped : Nat → Text → Text
  | 0, s => s
  | k + 1, s =>
    if s.length = 0 then s
    else if M (decode s).1 = (decode s).1 ∧ ((decode s).1 ≠ 65533 ∨ (decode s).2 ≠ 1) then s.take (decode s).2 ++ mapped k (s.drop (decode s).2)
    else emit M (decode s).1 ++ replaced M (s.drop (decode s).2).length (s.drop (decode s).2)

/-- Whether no character changes. -/
def still : Nat → Text → Bool
  | 0, _ => true
  | k + 1, s =>
    if s.length = 0 then true
    else if M (decode s).1 = (decode s).1 ∧ ((decode s).1 ≠ 65533 ∨ (decode s).2 ≠ 1) then still k (s.drop (decode s).2)
    else false

theorem emit_size (r : Int) : (emit M r).length ≤ 4 := by
  unfold emit; split
  · exact (add_size _).2
  · simp
theorem replaced_size (k : Nat) (s : Text) : (replaced M k s).length ≤ 4 * s.length := by
  induction k generalizing s with
  | zero => simp [replaced]
  | succ k ih =>
    unfold replaced; split
    · simp
    · have := ih (s.drop (decode s).2)
      have := emit_size M (decode s).1
      have := decode_size s (by omega)
      rw [List.length_append]; rw [List.length_drop] at *; omega
theorem mapped_size (k : Nat) (s : Text) : (mapped M k s).length ≤ 4 * s.length := by
  induction k generalizing s with
  | zero => simp only [mapped]; omega
  | succ k ih =>
    unfold mapped; split
    · omega
    have d := decode_size s (by omega)
    split
    · have := ih (s.drop (decode s).2)
      rw [List.length_append, List.length_take]; rw [List.length_drop] at *; omega
    · have := replaced_size M (s.drop (decode s).2).length (s.drop (decode s).2)
      have := emit_size M (decode s).1
      rw [List.length_append]; rw [List.length_drop] at *; omega

variable {M} {a z : Nat}

theorem emit_free (good : Good a z M) (hz : z < 128) (r : Nat) (h : r ≤ 1114111) : ∀ b ∈ emit M r, b.toNat < a ∨ z < b.toNat := by
  have ⟨g, l⟩ := good r h
  intro b hb
  unfold emit at hb
  split at hb
  · by_cases c : M r < 128
    · have ⟨e1, e2⟩ := add_small (M r) (by omega)
      rw [e1, List.mem_singleton] at hb; rw [hb, e2]; omega
    · have := add_large (M r) (by omega) b hb; omega
  · simp at hb
theorem replaced_free (good : Good a z M) (hz : z < 128) (k : Nat) (s : Text) : ∀ b ∈ replaced M k s, b.toNat < a ∨ z < b.toNat := by
  induction k generalizing s with
  | zero => simp [replaced]
  | succ k ih =>
    unfold replaced; split
    · simp
    · intro b hb
      rcases List.mem_append.mp hb with h | h
      · exact emit_free good hz _ (decode_size s (by omega)).2.2.2 b h
      · exact ih _ b h
theorem mapped_free (good : Good a z M) (hz : z < 128) (k : Nat) (s : Text) (hk : s.length ≤ k) : ∀ b ∈ mapped M k s, b.toNat < a ∨ z < b.toNat := by
  induction k generalizing s with
  | zero => rw [List.eq_nil_of_length_eq_zero (by omega : s.length = 0)]; simp [mapped]
  | succ k ih =>
    unfold mapped; split
    · rename_i e; rw [List.eq_nil_of_length_eq_zero e]; simp
    have d := decode_size s (by omega)
    split
    · rename_i same
      intro b hb
      rcases List.mem_append.mp hb with h | h
      · by_cases c : (decode s).1 < 128
        · have g := good _ d.2.2.2
          have w : (decode s).2 = 1 ∧ b.toNat = (decode s).1 := by
            match s, h, c with
            | x :: s, h, c =>
              have small : x.toNat < 128 := by
                rcases Nat.lt_or_ge x.toNat 128 with p | p
                · exact p
                · exfalso
                  have e : nth (x :: s) 0 = x.toNat := rfl
                  rw [decode_nth _ (by simp), if_neg (by omega)] at c
                  repeat' split at c
                  all_goals (simp only [] at c; omega)
              rw [decode_ascii _ _ small] at h ⊢
              simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at h
              rw [h]; exact ⟨rfl, rfl⟩
          omega
        · have := decoded_bytes s (by omega) same.2 (by omega) b h; omega
      · exact ih _ (by rw [List.length_drop]; omega) b h
    · intro b hb
      rcases List.mem_append.mp hb with h | h
      · exact emit_free good hz _ d.2.2.2 b h
      · exact replaced_free good hz _ _ b h
end

theorem rune_at (s : Text) (i : Nat) : runeAt s i = ((decode (s.drop i)).1 : Int) := by
  unfold runeAt; rw [if_neg (by omega), Int.toNat_natCast]
theorem next_at (s : Text) (i : Nat) : nextOffset s i = ((i + (decode (s.drop i)).2 : Nat) : Int) := by
  unfold nextOffset; rw [if_neg (by omega), Int.toNat_natCast]; omega

theorem or_some (x y : BitVec 64) (h : x.toNat ≠ 0) : ¬ (x ||| y).toInt = 0 := by
  intro e
  have e : x ||| y = 0 := by rw [← BitVec.ofInt_toInt (x := x ||| y), e]; rfl
  have e := congrArg BitVec.toNat e
  rw [BitVec.toNat_or] at e
  have le : x.toNat ≤ x.toNat ||| y.toNat := Nat.left_le_or
  rw [e] at le
  exact h (Nat.le_zero.mp le)

section
variable {S : Type} (next : Bool → Text → Int → Text → S) (done : Text → S) (panic : S)

/-- strings.Map starts its result. -/
theorem start_eq (s : Text) (i c w : Nat) (r : Int) (size : (s.length : Int) ≤ 9223372036854775803) (h : i + w ≤ s.length) (hw : c = w) :
    goStart next done panic s i r c = next true (s.take i ++ (if r ≥ 0 then goAdd [] r else [])) 0 (s.drop (i + w)) := by
  subst hw
  have w1 : (BitVec.ofInt 64 (4 + (s.length : Int))).toInt = 4 + (s.length : Int) := wrap _ (by omega)
  have w2 : (BitVec.ofInt 64 ((i : Int) + c)).toInt = ((i + c : Nat) : Int) := by rw [wrap _ (by omega)]; omega
  have some : (BitVec.ofInt 64 ((BitVec.ofInt 64 0) ||| (BitVec.ofInt 64 (4 + (s.length : Int)))).toInt).toNat ≠ 0 := by
    rw [BitVec.ofInt_toInt, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.zero_or, BitVec.toNat_ofInt]; omega
  unfold goStart
  simp only [w1, w2]
  rw [if_neg (by omega), if_pos (by omega)]
  by_cases p : r ≥ 0
  · rw [if_pos p, if_pos (by omega), if_neg (or_some _ _ some), if_pos p, add_append]
    simp only [Int.toNat_natCast, List.take_length, Int.toNat_zero, List.drop_zero, List.nil_append]
  · rw [if_neg p, if_pos (by omega), if_neg (or_some _ _ some), if_neg p]
    simp only [Int.toNat_natCast, List.take_length, Int.toNat_zero, List.drop_zero, List.nil_append, List.append_nil]

variable {M : Int → Int} (call : Int → (Int → S) → S) (decoded : Text → (Int × Int → S) → S)
  (hc : ∀ r : Nat, r ≤ 1114111 → ∀ k, call r k = k (M r)) (hd : ∀ s k, decoded s k = k (((decode s).1 : Int), ((decode s).2 : Int)))

include hd in
theorem change_start (s : Text) (i : Nat) (h : i < s.length)
    (changes : ¬ (M (decode (s.drop i)).1 = (decode (s.drop i)).1 ∧ ((decode (s.drop i)).1 ≠ 65533 ∨ (decode (s.drop i)).2 ≠ 1))) :
    ∃ c : Int, c = (decode (s.drop i)).2 ∧ goChange next done panic decoded s i (M (decode (s.drop i)).1) = goStart next done panic s i (M (decode (s.drop i)).1) c := by
  have some : 0 < (s.drop i).length := by rw [List.length_drop]; omega
  unfold goChange
  rw [rune_at]
  by_cases c : (decode (s.drop i)).1 = 65533
  · refine ⟨_, rfl, ?_⟩
    rw [if_pos (by omega), if_pos (by omega)]
    simp only [Int.toNat_natCast, List.take_length, hd]
    by_cases w : (decode (s.drop i)).2 = 1
    · rw [if_neg (by omega)]
    · rw [if_pos (by omega), if_neg (fun e => changes ⟨e, .inr w⟩)]
  · exact ⟨_, len_eq _ some c, by rw [if_neg (by omega)]⟩
include hd in
theorem change_eq (s : Text) (i : Nat) (size : (s.length : Int) ≤ 9223372036854775803) (h : i < s.length)
    (changes : ¬ (M (decode (s.drop i)).1 = (decode (s.drop i)).1 ∧ ((decode (s.drop i)).1 ≠ 65533 ∨ (decode (s.drop i)).2 ≠ 1))) :
    goChange next done panic decoded s i (M (decode (s.drop i)).1)
      = next true (s.take i ++ emit M (decode (s.drop i)).1) 0 (s.drop (i + (decode (s.drop i)).2)) := by
  have some : 0 < (s.drop i).length := by rw [List.length_drop]; omega
  have d := decode_size (s.drop i) some
  rw [List.length_drop] at d
  obtain ⟨c, w, e⟩ := change_start next done panic decoded hd s i h changes
  rw [e, w]; exact start_eq next done panic s i _ _ _ size (by omega) rfl

variable {s : Text} {run : Nat → Bool → Text → Int → Text → S}
  (goes : ∀ f s0 s1 s2 s3 t0 t1 t2 t3, mapStep next done panic call decoded s s0 s1 s2 s3 = next t0 t1 t2 t3 → run (f + 1) s0 s1 s2 s3 = run f t0 t1 t2 t3)
  (ends : ∀ f s0 s1 s2 s3 x, mapStep next done panic call decoded s s0 s1 s2 s3 = done x → run (f + 1) s0 s1 s2 s3 = done x)
include hc goes ends

theorem rest_run (t : Text) (k j : Nat) (h : t.length ≤ j + k) (text : Text) (f : Nat) (hf : k < f) :
    run f true text j t = done (text ++ replaced M k (t.drop j)) := by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  induction k generalizing j text f with
  | zero =>
    refine ends _ _ _ _ _ _ ?_
    rw [mapStep, if_pos rfl, if_neg (by omega), replaced, List.append_nil]
  | succ k ih =>
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    unfold replaced
    rw [List.length_drop]
    by_cases c : j < t.length
    · have d := decode_size (t.drop j) (by rw [List.length_drop]; omega)
      rw [if_neg (by omega), List.drop_drop]
      have := ih (j + (decode (t.drop j)).2) (by omega) (text ++ emit M (decode (t.drop j)).1) f (by omega)
      rw [List.append_assoc] at this
      rw [← this]
      refine goes _ _ _ _ _ _ _ _ _ ?_
      rw [mapStep, if_pos rfl, if_pos (by omega), rune_at, hc _ d.2.2.2, next_at]
      unfold emit
      by_cases p : M (decode (t.drop j)).1 ≥ 0
      · rw [if_pos p, if_pos p]
        by_cases q : M (decode (t.drop j)).1 < 128
        · rw [if_pos q, (add_small _ ⟨p, q⟩).1]
        · rw [if_neg q, add_append]
      · rw [if_neg p, if_neg p, List.append_nil]
    · rw [if_pos (by omega), List.append_nil]
      exact ends _ _ _ _ _ _ (by rw [mapStep, if_pos rfl, if_neg (by omega)])

include hd in
/-- strings.Map returns `mapped`. -/
theorem map_run (k i : Nat) (size : (s.length : Int) ≤ 9223372036854775803 ∨ still M k (s.drop i) = true) (hi : i ≤ s.length) (h : s.length ≤ i + k) (f : Nat) (hf : k + s.length + 1 < f) :
    run f false [] i [] = done (s.take i ++ mapped M k (s.drop i)) := by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have stop : ∀ i : Nat, i = s.length → ∀ f, run (f + 1) false [] i [] = done s := by
    intro i h f
    exact ends _ _ _ _ _ _ (by rw [mapStep, if_neg Bool.false_ne_true, if_neg (by omega), if_pos (by decide)])
  induction k generalizing i f with
  | zero => rw [stop i (by omega), mapped, List.take_append_drop]
  | succ k ih =>
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    unfold mapped
    unfold still at size
    rw [List.length_drop] at size ⊢
    by_cases c : i < s.length
    · have d := decode_size (s.drop i) (by rw [List.length_drop]; omega)
      rw [List.length_drop] at d
      rw [if_neg (by omega), List.drop_drop] at size ⊢
      by_cases same : M (decode (s.drop i)).1 = (decode (s.drop i)).1 ∧ ((decode (s.drop i)).1 ≠ 65533 ∨ (decode (s.drop i)).2 ≠ 1)
      · rw [if_pos same] at size
        rw [if_pos same, ← List.append_assoc, ← List.take_add, ← ih (i + (decode (s.drop i)).2) size (by omega) (by omega) f (by omega)]
        refine goes _ _ _ _ _ _ _ _ _ ?_
        rw [mapStep, if_neg Bool.false_ne_true, if_pos (by omega), rune_at, hc _ d.2.2.2, next_at, if_pos same.1]
        by_cases q : (decode (s.drop i)).1 = 65533
        · rw [if_neg (by omega)]
          unfold goChange
          rw [rune_at, if_pos (by omega), if_pos (by omega)]
          simp only [Int.toNat_natCast, List.take_length, hd]
          rw [if_pos (by omega), if_pos same.1, next_at]
        · rw [if_pos (by omega)]
      · rw [if_neg same] at size
        have size := size.resolve_right Bool.false_ne_true
        rw [if_neg same]
        refine (goes _ _ _ _ _ true (s.take i ++ emit M (decode (s.drop i)).1) 0 (s.drop (i + (decode (s.drop i)).2)) ?_).trans ?_
        · rw [mapStep, if_neg Bool.false_ne_true, if_pos (by omega), rune_at, hc _ d.2.2.2, next_at, change_eq next done panic decoded hd s i size c same]
          by_cases e : M (decode (s.drop i)).1 = (decode (s.drop i)).1
          · rw [if_pos e, if_neg]
            exact fun x => same ⟨e, .inl (by omega)⟩
          · rw [if_neg e]
        · have := rest_run next done panic call decoded hc goes ends (s.drop (i + (decode (s.drop i)).2)) (s.drop (i + (decode (s.drop i)).2)).length 0 (by omega)
            (s.take i ++ emit M (decode (s.drop i)).1) (f + 1) (by rw [List.length_drop]; omega)
          rw [show ((0 : Nat) : Int) = 0 from rfl, List.drop_zero, List.append_assoc] at this
          exact this
    · rw [if_pos (by omega), stop i (by omega), List.take_append_drop]

omit ends in
include hd in
/-- It panics if an int cannot hold the length that it asks for. -/
theorem map_stuck (large : 9223372036854775803 < (s.length : Int) ∧ (s.length : Int) ≤ 9223372036854775807)
    (stops : ∀ f s0 s1 s2 s3, mapStep next done panic call decoded s s0 s1 s2 s3 = panic → run (f + 1) s0 s1 s2 s3 = panic)
    (k i : Nat) (moves : still M k (s.drop i) = false) (f : Nat) (hf : k < f) : run f false [] i [] = panic := by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  induction k generalizing i f with
  | zero => exact absurd moves (by simp [still])
  | succ k ih =>
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    unfold still at moves
    rw [List.length_drop] at moves
    by_cases c : i < s.length
    · have d := decode_size (s.drop i) (by rw [List.length_drop]; omega)
      rw [List.length_drop] at d
      rw [if_neg (by omega), List.drop_drop] at moves
      by_cases same : M (decode (s.drop i)).1 = (decode (s.drop i)).1 ∧ ((decode (s.drop i)).1 ≠ 65533 ∨ (decode (s.drop i)).2 ≠ 1)
      · rw [if_pos same] at moves
        refine (goes _ _ _ _ _ _ _ _ _ ?_).trans (ih (i + (decode (s.drop i)).2) moves f (by omega))
        rw [mapStep, if_neg Bool.false_ne_true, if_pos (by omega), rune_at, hc _ d.2.2.2, next_at, if_pos same.1]
        by_cases q : (decode (s.drop i)).1 = 65533
        · rw [if_neg (by omega)]
          unfold goChange
          rw [rune_at, if_pos (by omega), if_pos (by omega)]
          simp only [Int.toNat_natCast, List.take_length, hd]
          rw [if_pos (by omega), if_pos same.1, next_at]
        · rw [if_pos (by omega)]
      · refine stops _ _ _ _ _ ?_
        have w : (BitVec.ofInt 64 (4 + (s.length : Int))).toInt < 0 := by rw [BitVec.toInt_ofInt, Int.bmod_def]; omega
        obtain ⟨x, _, e'⟩ := change_start next done panic decoded hd s i c same
        rw [mapStep, if_neg Bool.false_ne_true, if_pos (by omega), rune_at, hc _ d.2.2.2, e', goStart, if_pos w]
        by_cases e : M (decode (s.drop i)).1 = (decode (s.drop i)).1
        · rw [if_pos e, if_neg]
          exact fun x => same ⟨e, .inl (by omega)⟩
        · rw [if_neg e]
    · rw [if_pos (by omega)] at moves; exact absurd moves (by decide)
end

/-! ### The whole function -/

/-- What becomes of a byte of an ASCII string. -/
def letter (a z : BitVec 8) (shift : BitVec 8 → BitVec 8) (c : BitVec 8) : BitVec 8 := if a ≤ c ∧ c ≤ z then shift c else c

/-- Whether all characters of a string are ASCII. -/
def Ascii (s : Text) : Prop := ∀ b ∈ s, b.toNat < 128
instance (s : Text) : Decidable (Ascii s) := inferInstanceAs (Decidable (∀ b ∈ s, b.toNat < 128))

/-- What strings.ToLower or strings.ToUpper returns. -/
def change (a z : BitVec 8) (shift : BitVec 8 → BitVec 8) (M : Int → Int) (s : Text) : Text :=
  if Ascii s then s.map (letter a z shift) else mapped M s.length s

section
variable {S : Type} (a z : BitVec 8) (shift : BitVec 8 → BitVec 8) (next : Bool → Bool → Int → Text → Int → S) (done : Text → S) (panic : S)
  (call : Text → (Text → S) → S) {s : Text} {run : Nat → Bool → Bool → Int → Text → Int → S} (size : (s.length : Int) ≤ 9223372036854775807)
  (goes : ∀ f s0 s1 s2 s3 s4 t0 t1 t2 t3 t4, caseStep a z shift next done panic call s s0 s1 s2 s3 s4 = next t0 t1 t2 t3 t4 →
    run (f + 1) s0 s1 s2 s3 s4 = run f t0 t1 t2 t3 t4)
  (ends : ∀ f s0 s1 s2 s3 s4 x, caseStep a z shift next done panic call s s0 s1 s2 s3 s4 = done x → run (f + 1) s0 s1 s2 s3 s4 = done x)

theorem take_next (s : Text) (i : Nat) (h : i < s.length) : s.take (i + 1) = s.take i ++ [(s[i]?).getD 0] := by
  rw [List.take_succ, List.getElem?_eq_getElem h]; rfl
theorem byte_at (s : Text) (i : Nat) : nth s i = ((s[i]?).getD 0).toNat := rfl

include size goes ends in
/-- The loop that writes the result. -/
theorem write (k i pos : Nat) (h : s.length ≤ i + k) (hi : i ≤ s.length) (hp : pos ≤ i) (text : Text)
    (same : text ++ (s.take i).drop pos = (s.take i).map (letter a z shift)) (f : Nat) (hf : k < f) :
    run f true false pos text i = done (s.map (letter a z shift)) := by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  induction k generalizing i pos text f with
  | zero =>
    have e : i = s.length := by omega
    subst e
    rw [List.take_length] at same
    refine ends _ _ _ _ _ _ _ ?_
    rw [caseStep, if_pos rfl, if_neg (by omega)]
    by_cases c : pos < s.length
    · rw [if_pos (by omega), if_pos (by omega)]; simp only [Int.toNat_natCast, List.take_length]; rw [same]
    · rw [if_neg (by omega)]; rw [List.drop_eq_nil_of_le (by omega), List.append_nil] at same; rw [same]
  | succ k ih =>
    by_cases c : i < s.length
    · obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      have w : (BitVec.ofInt 64 (1 + (i : Int))).toInt = ((i + 1 : Nat) : Int) := by rw [wrap _ (by omega)]; omega
      have t := take_next s i c
      by_cases p : a ≤ (s[i]?).getD 0 ∧ (s[i]?).getD 0 ≤ z
      · have eq : text ++ (s.take i).drop pos ++ [shift ((s[i]?).getD 0)] ++ (s.take (i + 1)).drop (i + 1) = (s.take (i + 1)).map (letter a z shift) := by
          rw [List.drop_eq_nil_of_le (as := s.take (i + 1)) (by rw [List.length_take]; omega), List.append_nil, same, t, List.map_append, List.map_singleton, letter, if_pos p]
        refine (goes _ _ _ _ _ _ true false ((i + 1 : Nat) : Int) (text ++ (s.take i).drop pos ++ [shift ((s[i]?).getD 0)]) ((i + 1 : Nat) : Int) ?_).trans
          (ih _ _ (by omega) (by omega) (by omega) _ eq f (by omega))
        rw [caseStep, if_pos rfl, if_pos (by omega), if_pos (by omega)]
        simp only [Int.toNat_natCast, w]
        rw [if_pos p.1, if_pos p.2]
        by_cases q : pos < i
        · rw [if_pos (by omega), if_pos (by omega)]
        · rw [if_neg (by omega), List.drop_eq_nil_of_le (by rw [List.length_take]; omega), List.append_nil]
      · have eq : text ++ (s.take (i + 1)).drop pos = (s.take (i + 1)).map (letter a z shift) := by
          rw [t, List.drop_append_of_le_length (by rw [List.length_take]; omega), List.map_append, List.map_singleton, letter, if_neg p, ← same, List.append_assoc]
        refine (goes _ _ _ _ _ _ true false pos text ((i + 1 : Nat) : Int) ?_).trans (ih _ _ (by omega) (by omega) (by omega) _ eq f (by omega))
        rw [caseStep, if_pos rfl, if_pos (by omega), if_pos (by omega)]
        simp only [Int.toNat_natCast, w]
        by_cases q : a ≤ (s[i]?).getD 0
        · rw [if_pos q, if_neg (fun x => p ⟨q, x⟩)]
        · rw [if_neg q]
    · have e : i = s.length := by omega
      subst e
      exact ih _ _ (by omega) (by omega) hp _ same f (by omega)

include size goes ends in
/-- strings.ToLower and strings.ToUpper return `change`. -/
theorem change_run {M : Int → Int} (hc : ¬ Ascii s → ∀ k, call s k = k (mapped M s.length s)) (k i : Nat) (h : s.length ≤ i + k) (hi : i ≤ s.length)
    (some : Bool) (ascii : ∀ b ∈ s.take i, b.toNat < 128) (same : some = false → (s.take i).map (letter a z shift) = s.take i) (f : Nat) (hf : k + s.length + 1 < f) :
    run f false some i [] 0 = done (change a z shift M s) := by
  have stop : ∀ (i : Nat) some, i = s.length → (∀ b ∈ s.take i, b.toNat < 128) → (some = false → (s.take i).map (letter a z shift) = s.take i) → ∀ f, s.length < f →
      run (f + 1) false some i [] 0 = done (change a z shift M s) := by
    intro i some e ascii same f hf
    subst e
    rw [List.take_length] at ascii same
    unfold change
    rw [if_pos (show Ascii s from ascii)]
    cases some with
    | true =>
      refine (goes _ _ _ _ _ _ true false 0 [] 0 ?_).trans (write a z shift next done panic call size goes ends s.length 0 0 (by omega) (by omega) (by omega) [] rfl f hf)
      rw [caseStep, if_neg Bool.false_ne_true, if_neg (by omega), if_pos rfl, if_pos rfl]
    | false =>
      rw [same rfl]
      exact ends _ _ _ _ _ _ _ (by rw [caseStep, if_neg Bool.false_ne_true, if_neg (by omega), if_pos rfl, if_neg Bool.false_ne_true])
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  induction k generalizing i some f with
  | zero => exact stop i some (by omega) ascii same f (by omega)
  | succ k ih =>
    by_cases c : i < s.length
    · have t := take_next s i c
      by_cases p : (s[i]?).getD 0 ≥ 128
      · have not : ¬ Ascii s := by
          intro x
          have := x ((s[i]?).getD 0) (by rw [List.getElem?_eq_getElem c]; exact List.getElem_mem c)
          have p : 128 ≤ ((s[i]?).getD 0).toNat := p
          omega
        refine ends _ _ _ _ _ _ _ ?_
        rw [caseStep, if_neg Bool.false_ne_true, if_pos (by omega), if_pos (by omega), if_pos (by simpa using p), if_neg Bool.false_ne_true, hc not, change, if_neg not]
      · obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
        have w : (BitVec.ofInt 64 (1 + (i : Int))).toInt = ((i + 1 : Nat) : Int) := by rw [wrap _ (by omega)]; omega
        have ascii' : ∀ b ∈ s.take (i + 1), b.toNat < 128 := by
          rw [t]; intro b hb
          rcases List.mem_append.mp hb with h | h
          · exact ascii b h
          · rw [List.mem_singleton] at h; subst h; exact Nat.lt_of_not_le p
        have step : ∀ some', (some = true → some' = true) → (some = false → some' = decide (a ≤ (s[i]?).getD 0 ∧ (s[i]?).getD 0 ≤ z)) →
            run (f + 1) false some' ((i + 1 : Nat) : Int) [] 0 = done (change a z shift M s) := by
          intro some' h1 h2
          refine ih (i + 1) (by omega) (by omega) some' ascii' ?_ f (by omega)
          intro e
          cases some with
          | true => rw [h1 rfl] at e; exact absurd e (by decide)
          | false =>
            have h2 := h2 rfl
            rw [e] at h2
            rw [t, List.map_append, List.map_singleton, same rfl, letter, if_neg (of_decide_eq_false h2.symm)]
        cases some with
        | true =>
          refine (goes _ _ _ _ _ _ false true ((i + 1 : Nat) : Int) [] 0 ?_).trans (step true (fun _ => rfl) (fun h => absurd h (by decide)))
          rw [caseStep, if_neg Bool.false_ne_true, if_pos (by omega), if_pos (by omega), if_neg (by simpa using p), if_pos rfl, w]
        | false =>
          refine (goes _ _ _ _ _ _ false _ ((i + 1 : Nat) : Int) [] 0 ?_).trans (step _ (fun h => absurd h (by decide)) (fun _ => rfl))
          rw [caseStep, if_neg Bool.false_ne_true, if_pos (by omega), if_pos (by omega), if_neg (by simpa using p), if_neg Bool.false_ne_true, w]
          simp only [Int.toNat_natCast]
          by_cases q : a ≤ (s[i]?).getD 0
          · rw [if_pos q]; simp only [q, true_and]
          · rw [if_neg q]; simp only [q, false_and, decide_false]
    · exact stop i some (by omega) ascii same f (by omega)

omit ends in
include size goes in
/-- They panic if strings.Map does. -/
theorem change_stuck (hc : ∀ k, call s k = panic)
    (stops : ∀ f s0 s1 s2 s3 s4, caseStep a z shift next done panic call s s0 s1 s2 s3 s4 = panic → run (f + 1) s0 s1 s2 s3 s4 = panic)
    (k i : Nat) (h : s.length ≤ i + k) (not : ∃ b ∈ s.drop i, 128 ≤ b.toNat) (some : Bool) (f : Nat) (hf : k < f) : run f false some i [] 0 = panic := by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  induction k generalizing i some f with
  | zero => obtain ⟨b, hb, _⟩ := not; rw [List.drop_eq_nil_of_le (by omega)] at hb; simp at hb
  | succ k ih =>
    obtain ⟨b, hb, large⟩ := not
    have c : i < s.length := by
      rcases Nat.lt_or_ge i s.length with c | c
      · exact c
      · rw [List.drop_eq_nil_of_le c] at hb; simp at hb
    by_cases p : (s[i]?).getD 0 ≥ 128
    · refine stops _ _ _ _ _ _ ?_
      rw [caseStep, if_neg Bool.false_ne_true, if_pos (by omega), if_pos (by omega), if_pos (by simpa using p), if_neg Bool.false_ne_true, hc]
    · obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      have w : (BitVec.ofInt 64 (1 + (i : Int))).toInt = ((i + 1 : Nat) : Int) := by rw [wrap _ (by omega)]; omega
      have later : ∃ b ∈ s.drop (i + 1), 128 ≤ b.toNat := by
        rw [List.drop_eq_getElem_cons c] at hb
        rcases List.mem_cons.mp hb with e | e
        · rw [List.getElem?_eq_getElem c, Option.getD_some, ← e] at p; exact absurd large p
        · exact ⟨b, e, large⟩
      cases some with
      | true =>
        refine (goes _ _ _ _ _ _ false true ((i + 1 : Nat) : Int) [] 0 ?_).trans (ih _ (by omega) later _ f (by omega))
        rw [caseStep, if_neg Bool.false_ne_true, if_pos (by omega), if_pos (by omega), if_neg (by simpa using p), if_pos rfl, w]
      | false =>
        refine (goes _ _ _ _ _ _ false (decide (a ≤ (s[i]?).getD 0 ∧ (s[i]?).getD 0 ≤ z)) ((i + 1 : Nat) : Int) [] 0 ?_).trans (ih _ (by omega) later _ f (by omega))
        rw [caseStep, if_neg Bool.false_ne_true, if_pos (by omega), if_pos (by omega), if_neg (by simpa using p), if_neg Bool.false_ne_true, w]
        simp only [Int.toNat_natCast]
        by_cases q : a ≤ (s[i]?).getD 0
        · rw [if_pos q]; simp only [q, true_and]
        · rw [if_neg q]; simp only [q, false_and, decide_false]
end

/-! ### Rules about the result -/

/-- What strings.ToLower returns. M says what becomes of each character. -/
def lower (M : Int → Int) (s : Text) : Text := change 65 90 (fun c => c + 32) M s
/-- What strings.ToUpper returns. -/
def upper (M : Int → Int) (s : Text) : Text := change 97 122 (fun c => c - 32) M s

/-- The function does not panic. M says what becomes of each character. -/
def Fits (M : Int → Int) (s : Text) : Prop :=
  (s.length : Int) ≤ 9223372036854775807 ∧ (Ascii s ∨ (s.length : Int) ≤ 9223372036854775803 ∨ still M s.length s = true)

/-- If it does, the string has a byte outside ASCII. -/
theorem refused {M : Int → Int} {s : Text} (h : ¬ Fits M s) (most : (s.length : Int) ≤ 9223372036854775807) :
    ∃ i : Int, 0 ≤ i ∧ i < s.length ∧ ((s[i.toNat]?).getD 0) ≥ 128 := by
  have h : ¬ Ascii s := fun a => h ⟨most, .inl a⟩
  unfold Ascii at h
  simp only [Classical.not_forall] at h
  obtain ⟨b, hb, large⟩ := h
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hb
  refine ⟨i, by omega, by omega, ?_⟩
  rw [Int.toNat_natCast, List.getElem?_eq_getElem hi, Option.getD_some, e]
  exact Nat.le_of_not_lt large

theorem ascii_at {s : Text} (h : ∀ i : Nat, i < s.length → ((s[i]?).getD 0).toNat < 128) : Ascii s := by
  intro b hb
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hb
  have := h i hi
  rwa [List.getElem?_eq_getElem hi, Option.getD_some, e] at this

theorem change_size (a z : BitVec 8) (shift : BitVec 8 → BitVec 8) (M : Int → Int) (s : Text) : (change a z shift M s).length ≤ 4 * s.length := by
  unfold change; split
  · rw [List.length_map]; omega
  · exact mapped_size M _ s
theorem change_free {a z : BitVec 8} {shift : BitVec 8 → BitVec 8} {M : Int → Int} {x y : Nat} (good : Good x y M) (hy : y < 128) (hx : 0 < x)
    (ha : a.toNat = x) (hz : z.toNat = y) (hs : ∀ c, a ≤ c → c ≤ z → (shift c).toNat < x ∨ y < (shift c).toNat) (s : Text) (i : Nat) :
    (((change a z shift M s)[i]?).getD 0).toNat < x ∨ y < (((change a z shift M s)[i]?).getD 0).toNat := by
  rcases Nat.lt_or_ge i (change a z shift M s).length with h | h
  · rw [List.getElem?_eq_getElem h, Option.getD_some]
    have h := List.getElem_mem h
    generalize (change a z shift M s)[i] = b at *
    unfold change at h
    split at h
    · obtain ⟨c, _, e⟩ := List.mem_map.mp h
      unfold letter at e
      split at e
      · rename_i q; subst e; exact hs c q.1 q.2
      · rename_i q; subst e
        rw [BitVec.le_def, BitVec.le_def, ha, hz] at q; omega
    · exact mapped_free good hy _ s (Nat.le_refl _) b h
  · rw [List.getElem?_eq_none h]; exact .inl hx

theorem lower_size (M : Int → Int) (s : Text) : (lower M s).length ≤ 4 * s.length := change_size ..
theorem upper_size (M : Int → Int) (s : Text) : (upper M s).length ≤ 4 * s.length := change_size ..
theorem lower_free {M : Int → Int} (good : Good 65 90 M) (s : Text) (i : Nat) : (((lower M s)[i]?).getD 0).toNat < 65 ∨ 90 < (((lower M s)[i]?).getD 0).toNat :=
  change_free (x := 65) (y := 90) good (by decide) (by decide) rfl rfl (by decide +revert) s i
theorem upper_free {M : Int → Int} (good : Good 97 122 M) (s : Text) (i : Nat) : (((upper M s)[i]?).getD 0).toNat < 97 ∨ 122 < (((upper M s)[i]?).getD 0).toNat :=
  change_free (x := 97) (y := 122) good (by decide) (by decide) rfl rfl (by decide +revert) s i

theorem lower_ascii (M : Int → Int) {s : Text} (h : Ascii s) : (lower M s).length = s.length := by
  unfold lower change; rw [if_pos h, List.length_map]
theorem upper_ascii (M : Int → Int) {s : Text} (h : Ascii s) : (upper M s).length = s.length := by
  unfold upper change; rw [if_pos h, List.length_map]
theorem change_at (a z : BitVec 8) (shift : BitVec 8 → BitVec 8) (M : Int → Int) {s : Text} (h : Ascii s) (i : Nat) (some : ¬ (a ≤ 0 ∧ 0 ≤ z)) :
    ((change a z shift M s)[i]?).getD 0 = letter a z shift ((s[i]?).getD 0) := by
  unfold change; rw [if_pos h, List.getElem?_map]
  cases s[i]? with
  | none => exact (if_neg some).symm
  | some c => rfl
theorem lower_letter (c : BitVec 8) : (65 ≤ c.toNat ∧ c.toNat ≤ 90 ∧ (letter 65 90 (fun c => c + 32) c).toNat = c.toNat + 32) ∨
    ((c.toNat < 65 ∨ 90 < c.toNat) ∧ (letter 65 90 (fun c => c + 32) c).toNat = c.toNat) := by decide +revert
theorem upper_letter (c : BitVec 8) : (97 ≤ c.toNat ∧ c.toNat ≤ 122 ∧ (letter 97 122 (fun c => c - 32) c).toNat = c.toNat - 32) ∨
    ((c.toNat < 97 ∨ 122 < c.toNat) ∧ (letter 97 122 (fun c => c - 32) c).toNat = c.toNat) := by decide +revert
theorem lower_at (M : Int → Int) {s : Text} (h : Ascii s) (i : Nat) :
    (65 ≤ ((s[i]?).getD 0).toNat ∧ ((s[i]?).getD 0).toNat ≤ 90 ∧ (((lower M s)[i]?).getD 0).toNat = ((s[i]?).getD 0).toNat + 32) ∨
    ((((s[i]?).getD 0).toNat < 65 ∨ 90 < ((s[i]?).getD 0).toNat) ∧ (((lower M s)[i]?).getD 0).toNat = ((s[i]?).getD 0).toNat) := by
  rw [lower, change_at _ _ _ _ h i (by decide)]; exact lower_letter _
theorem upper_at (M : Int → Int) {s : Text} (h : Ascii s) (i : Nat) :
    (97 ≤ ((s[i]?).getD 0).toNat ∧ ((s[i]?).getD 0).toNat ≤ 122 ∧ (((upper M s)[i]?).getD 0).toNat = ((s[i]?).getD 0).toNat - 32) ∨
    ((((s[i]?).getD 0).toNat < 97 ∨ 122 < ((s[i]?).getD 0).toNat) ∧ (((upper M s)[i]?).getD 0).toNat = ((s[i]?).getD 0).toNat) := by
  rw [upper, change_at _ _ _ _ h i (by decide)]; exact upper_letter _

theorem change_same (a z : BitVec 8) (shift : BitVec 8 → BitVec 8) (M : Int → Int) {s : Text} (h : Ascii s) (none : ∀ b ∈ s, letter a z shift b = b) : change a z shift M s = s := by
  unfold change; rw [if_pos h]; exact (List.map_congr_left none).trans (List.map_id' _)
theorem lower_same (M : Int → Int) {s : Text} (h : ∀ i : Nat, i < s.length → ((s[i]?).getD 0).toNat < 128 ∧ (((s[i]?).getD 0).toNat < 65 ∨ 90 < ((s[i]?).getD 0).toNat)) :
    lower M s = s := by
  refine change_same _ _ _ M (ascii_at fun i k => (h i k).1) ?_
  intro b hb
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hb
  have := h i hi
  rw [List.getElem?_eq_getElem hi, Option.getD_some, e] at this
  exact if_neg (by rw [BitVec.le_def, BitVec.le_def]; show ¬ (65 ≤ b.toNat ∧ b.toNat ≤ 90); omega)
theorem upper_same (M : Int → Int) {s : Text} (h : ∀ i : Nat, i < s.length → ((s[i]?).getD 0).toNat < 128 ∧ (((s[i]?).getD 0).toNat < 97 ∨ 122 < ((s[i]?).getD 0).toNat)) :
    upper M s = s := by
  refine change_same _ _ _ M (ascii_at fun i k => (h i k).1) ?_
  intro b hb
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hb
  have := h i hi
  rw [List.getElem?_eq_getElem hi, Option.getD_some, e] at this
  exact if_neg (by rw [BitVec.le_def, BitVec.le_def]; show ¬ (97 ≤ b.toNat ∧ b.toNat ≤ 122); omega)
/-- Both keep a string ASCII, and doing the same twice changes nothing more. -/
theorem lower_keeps (M : Int → Int) {s : Text} (h : Ascii s) : Ascii (lower M s) := ascii_at fun i hi => by
  have a := lower_at M h i
  rw [lower_ascii M h] at hi
  have b := h ((s[i]?).getD 0) (by rw [List.getElem?_eq_getElem hi]; exact List.getElem_mem hi)
  omega
theorem upper_keeps (M : Int → Int) {s : Text} (h : Ascii s) : Ascii (upper M s) := ascii_at fun i hi => by
  have a := upper_at M h i
  rw [upper_ascii M h] at hi
  have b := h ((s[i]?).getD 0) (by rw [List.getElem?_eq_getElem hi]; exact List.getElem_mem hi)
  omega
theorem lower_twice {M : Int → Int} (good : Good 65 90 M) {s : Text} (h : Ascii s) : lower M (lower M s) = lower M s :=
  lower_same M fun i hi => ⟨lower_keeps M h _ (by rw [List.getElem?_eq_getElem hi]; exact List.getElem_mem hi), lower_free good s i⟩
theorem upper_twice {M : Int → Int} (good : Good 97 122 M) {s : Text} (h : Ascii s) : upper M (upper M s) = upper M s :=
  upper_same M fun i hi => ⟨upper_keeps M h _ (by rw [List.getElem?_eq_getElem hi]; exact List.getElem_mem hi), upper_free good s i⟩

/-- Prove something about one byte from what the loops have seen. -/
macro "seen_byte" : tactic => `(tactic| (
  (try simp only [Int.reduceAdd, Int.reduceNeg, BitVec.reduceOfInt, BitVec.reduceToInt] at *)
  (try seen_facts)
  (try simp only [BitVec.le_def, BitVec.lt_def, BitVec.toNat_eq, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat, gt_iff_lt, ge_iff_le, Nat.reducePow, Nat.reduceMod] at *)
  omega))

/-- Prove that a string is ASCII from what the loops have seen. -/
syntax "case_ascii" : tactic
macro_rules | `(tactic| case_ascii) => `(tactic| first
  | assumption
  | (refine lower_keeps _ ?_; case_ascii)
  | (refine upper_keeps _ ?_; case_ascii)
  | (refine ascii_at ?_
     intro i known
     seen_byte))

/-- Whether this is what a function here returns, its string and what is known
about its characters. -/
def result? (e : Expr) : Option (Bool × Expr × Expr × Expr) := do
  let up ← if e.isAppOfArity ``lower 2 then some false else if e.isAppOfArity ``upper 2 then some true else none
  if e.hasLooseBVars then none
  let .const M _ := e.appFn!.appArg! | none
  return (up, e.appArg!, .const M [], .const (M ++ `good) [])

/-- Add what `t` proves. -/
def tryLearn (goal : MetaM Expr) (t : TacticM Syntax) : TacticM Bool := do
  let saved ← saveState
  try
    let m ← withMainContext do mkFreshExprSyntheticOpaqueMVar (← goal)
    let goals ← getGoals
    let rest ← Tactic.run m.mvarId! (Tactic.withoutRecover do evalTactic (← t))
    setGoals goals
    unless rest.isEmpty do throwError "open goals"
    learn (instantiateMVars m)
    return true
  catch _ => saved.restore; return false

/-- Prove that a result is the string itself, or that a second call changes nothing. -/
elab "case_rule" : tactic => do
  let good (up : Bool) : TacticM Term := do
    let some (_, _, _, good) := (← allTerms).findSome? fun e => do let r ← result? e; if r.1 == up then some r else none | throwError "no result"
    Term.exprToSyntax good
  let twice (up : Bool) : TacticM Unit := do
    let good ← good up
    if up then evalTactic (← `(tactic| (refine upper_twice $good ?_; case_ascii)))
    else evalTactic (← `(tactic| (refine lower_twice $good ?_; case_ascii)))
  let tries : List (TacticM Unit) := [twice false, twice true,
    do evalTactic (← `(tactic| (first | refine lower_same _ ?_ | refine upper_same _ ?_
                                intro i known
                                seen_byte)))]
  for t in tries do
    let saved ← saveState
    try t; return catch _ => saved.restore
  throwError "another goal"

/-- Add what is known about each result. -/
elab "case_facts" : tactic => do
  let mut found := false
  -- What is learned about a byte of a result can be about one of its string.
  for e in (← allTerms).reverse do
    let some (up, s, M, good) := result? e | continue
    found := true
    let all ← allTerms
    let name (low high : Name) := if up then high else low
    learn (return mkApp2 (mkConst (name ``lower_size ``upper_size)) M s)
    -- Only a loop over the string can tell.
    let looked ← withMainContext do return (← getLCtx).decls.any fun d? => match d? with
      | some d => d.type.isAppOf ``Ascii || (d.type.find? (·.isConstOf ``RuleArithmetic.Each)).isSome
      | none => false
    let known ← pure looked <&&> tryLearn (return mkApp (mkConst ``Ascii) s) `(tactic| case_ascii)
    let ascii ← if known then withMainContext do return (← getLCtx).lastDecl.map (·.toExpr) else pure none
    if let some h := ascii then
      learn (return mkApp3 (mkConst (name ``lower_ascii ``upper_ascii)) M s h)
      if all.any fun x => match x.eq? with | some (_, a, b) => a == e && b == s || a == s && b == e | none => false then
        discard <| tryLearn (mkEq e s) `(tactic| case_rule)
    for x in all do
      let (``Option.getD, #[_, get, _]) := x.getAppFnArgs | continue
      let (``GetElem?.getElem?, #[_, _, _, _, _, l, i]) := get.getAppFnArgs | continue
      if l != e || i.hasLooseBVars then continue
      learn (return mkApp4 (mkConst (name ``lower_free ``upper_free)) M good s i)
      if let some h := ascii then learn (return mkApp4 (mkConst (name ``lower_at ``upper_at)) M s h i)
  unless found do throwError "no result"

/-- Prove that the function does not panic. -/
elab "case_fits" : tactic => do
  unless (← instantiateMVars (← getMainTarget)).isAppOf ``Fits do throwError "another goal"
  evalTactic (← `(tactic| first
    | assumption
    | exact ⟨by omega, .inr (.inl (by omega))⟩
    | (refine ⟨by omega, .inl ?_⟩; case_ascii)
    | ((try case_facts)
       first
       | (refine ⟨?_, .inr (.inl ?_)⟩ <;> (simp only [List.length_append, List.length_take, List.length_drop, List.length_cons, List.length_nil]; omega))
       | exact ⟨by omega, .inl (by case_ascii)⟩)))

/-! ### Finding the functions in a generated model -/

/-- Show that the function `n` in a model is utf8.DecodeRuneInString. -/
elab "decodes " n:ident : tactic => do
  let t ← linkRune n.getId (← `(64))
  evalTactic (← `(tactic| exact $t))

/-- Commands that show that the function `n` is strings.ToLower or strings.ToUpper.
M stands for what its tables say. Another copy of the function in the same model has equal tables. -/
def links (up : Bool) (n : Name) : Command.CommandElabM (Array Syntax) := do
  let map := callee n 0
  let rune := callee map 0
  let to := callee rune 0
  let conv := callee to 0
  let (find, row) := (callee conv 0, callee conv 1)
  -- The search starts with all rows of the table.
  let some start := ((← getEnv).find? (find ++ `entry)).bind (·.value?) | return #[]
  let some all := start.find? (·.isAppOfArity (find ++ `Step.next) 2) | return #[]
  let some rows := (number? all.appArg!).map Int.toNat | return #[]
  let M := `RuleCase.Model ++ if up then `upper else `lower
  let m := mkIdent M
  let #[impl, run, step, ran, next, done, panic, out, written, refuses] := idents n
    #["implementation", "run", "step", "ran0", "Step.next", "Step.done", "Step.panic", "Step.exhausted", "written", "refuses"] | return #[]
  let #[mImpl, mRun, mStep, mRan, mNext, mDone, mPanic, mOut, mapped, stuck] := idents map
    #["implementation", "run", "step", "ran0", "Step.next", "Step.done", "Step.panic", "Step.exhausted", "maps", "stuck"] | return #[]
  let #[rImpl, rRan, rDone, rPanic, rOut, runes] := idents rune #["implementation", "ran0", "Step.done", "Step.panic", "Step.exhausted", "converts"] | return #[]
  let #[tImpl, tRan, tDone, tPanic, tOut, converted] := idents to #["implementation", "ran0", "Step.done", "Step.panic", "Step.exhausted", "converts"] | return #[]
  let #[cImpl, cRan, cDone, cPanic, cOut, tabled] := idents conv #["implementation", "ran0", "Step.done", "Step.panic", "Step.exhausted", "converts"] | return #[]
  let #[fImpl, fRun, fStep, fNext, fDone, fPanic, lo, hi, los, his, found] := idents find
    #["implementation", "run", "step", "Step.next", "Step.done", "Step.panic", "table0", "table1", "table0Values", "table1Values", "finds"] | return #[]
  let #[delta, base, deltas, bases, wImpl] := idents row #["table0", "table1", "table0Values", "table1Values", "implementation"] | return #[]
  let #[dImpl, reads] := idents (callee map 1) #["implementation", "reads"] | return #[]
  let #[follow, check, value, stop] := idents .anonymous #["Vergo.Run.bind", "Vergo.Outcome.bindOr", "Vergo.Outcome.done", "Vergo.Outcome.panic"] | return #[]
  let size := quote rows
  let bit ← if up then `((0 : BitVec 64)) else `((1 : BitVec 64))
  let table ← `(RuleCase.tabled $lo $hi $base $delta $size $bit)
  let (a, z) := if up then (Syntax.mkNumLit "97", Syntax.mkNumLit "122") else (Syntax.mkNumLit "65", Syntax.mkNumLit "90")
  let moves ← if up then `(fun r : Int => (BitVec.ofInt 32 (r - (32 : Int))).toInt) else `(fun r : Int => (BitVec.ofInt 32 ((32 : Int) + r)).toInt)
  let chars ← `(RuleCase.runes $lo $hi $base $delta $size $bit $a $z $moves)
  let shift ← if up then `(fun c => c - 32) else `(fun c => c + 32)
  let whole := mkIdent (if up then ``upper else ``lower)
  let mut commands : Array Syntax := #[]
  unless (← getEnv).contains M do
    commands := #[
      ← `(command| def $(mkIdent (`_root_ ++ M)) : Int → Int := $chars),
      ← `(command| theorem $(mkIdent (`_root_ ++ M ++ `good)) : Good $a $z $m := by
        show Good $a $z $chars
        have all : allFine $a $z ($lo (-1)) ($hi (-1)) ($base (-1)) ($delta (-1)) $size $los $his $bases $deltas = true := by decide +kernel
        refine runes_good $lo $hi $base $delta $size $bit $a $z $moves (by decide) ?_ (by decide) (fun i h => by
          rw [show $lo i = ($los[i]?).getD ($lo (-1)) from in_table $los _ i, show $hi i = ($his[i]?).getD ($hi (-1)) from in_table $his _ i,
            show $base i = ($bases[i]?).getD ($base (-1)) from in_table $bases _ i, show $delta i = ($deltas[i]?).getD ($delta (-1)) from in_table $deltas _ i]
          exact all_fine all h)
        intro r _ _
        dsimp only
        rw [wrap32 _ (by omega)]; omega)]
  return commands ++ #[
    ← `(command| theorem $found (r : Int) (f : Nat) (hf : $size < f) : $fImpl r f = $fDone (find $lo $hi r $size 0 $size) :=
      search $lo $hi $size $fNext $fDone $fPanic (by decide) r (run := $fRun r)
        (by intro f s0 s1 t0 t1 h; have h : $fStep r s0 s1 = _ := h; rw [$fRun:ident, h])
        (by intro f s0 s1 x h; have h : $fStep r s0 s1 = _ := h; rw [$fRun:ident, h]) $size 0 $size (Nat.le_refl _) (by omega) f hf),
    ← `(command| theorem $tabled (r : Int) (f : Nat) (hf : $size < f) : ∃ b, $cImpl r f = $cDone ($table r) b := by
      show ∃ b, $follow ($cRan ($fImpl r f)) (fun i => if i ≠ (-1 : Int) then $check ($wImpl r i) (fun c => $cDone c true) $cPanic else $cDone r false) $cPanic $cOut = _
      rw [$found:ident r f hf]
      rcases find_row $lo $hi $size r $size 0 $size (Nat.le_refl _) with e | ⟨i, hi, e, _⟩
      · refine ⟨false, ?_⟩
        rw [RuleCase.tabled, if_pos e, e]; rfl
      · refine ⟨true, ?_⟩
        rw [RuleCase.tabled, e, if_neg (by omega)]
        have x : $wImpl r i = $value _ := convert_eq $base $delta $size $bit $value $stop r i hi
        show (if (i : Int) ≠ (-1) then $check ($wImpl r i) (fun c => $cDone c true) $cPanic else $cDone r false) = _
        rw [if_pos (by omega), x]; rfl),
    ← `(command| theorem $converted (r : Int) (f : Nat) (hf : $size < f) : $tImpl r f = $tDone ($table r) := by
      obtain ⟨b, h⟩ := $tabled r f hf
      show $follow ($tRan ($cImpl r f)) _ $tPanic $tOut = _
      rw [h]; rfl),
    ← `(command| theorem $runes (r : Int) (f : Nat) (hf : $size < f) : $rImpl r f = $rDone ($m r) :=
      goCase_eq $lo $hi $base $delta $size $bit $rDone $a $z $moves (fun r k => $follow ($rRan ($tImpl r f)) k $rPanic $rOut) r (fun k => by
        show $follow ($rRan ($tImpl r f)) k $rPanic $rOut = _
        rw [$converted:ident r f hf]; rfl)),
    ← `(command| theorem $reads (s : Text) : $dImpl s = $value (((decode s).1 : Int), ((decode s).2 : Int)) := by
      revert s; decodes $(mkIdent (callee map 1))),
    ← `(command| theorem $mapped (s : Text) (small : (s.length : Int) ≤ 9223372036854775803 ∨ still $m s.length s = true) (f : Nat) (hf : 2 * s.length + $size + 3 < f) :
        $mImpl s f = $mDone (RuleCase.mapped $m s.length s) := by
      have := map_run $mNext $mDone $mPanic (M := $m) (fun r k => $follow ($mRan ($rImpl r f)) k $mPanic $mOut) (fun s k => $check ($dImpl s) k $mPanic)
        (fun r _ k => by show $follow ($mRan ($rImpl r f)) k $mPanic $mOut = _; rw [$runes:ident r f (by omega)]; rfl)
        (fun s k => by show $check ($dImpl s) k $mPanic = _; rw [$reads:ident s]; rfl) (s := s) (run := $mRun s f)
        (by intro g s0 s1 s2 s3 t0 t1 t2 t3 h; have h : $mStep s f s0 s1 s2 s3 = _ := h; rw [$mRun:ident, h])
        (by intro g s0 s1 s2 s3 x h; have h : $mStep s f s0 s1 s2 s3 = _ := h; rw [$mRun:ident, h]) s.length 0 small (Nat.zero_le _) (by omega) f (by omega)
      exact this),
    ← `(command| theorem $stuck (s : Text) (h : 9223372036854775803 < (s.length : Int) ∧ (s.length : Int) ≤ 9223372036854775807) (moves : still $m s.length s = false) (f : Nat)
        (hf : s.length + $size < f) : $mImpl s f = $mPanic := by
      have := map_stuck $mNext $mDone $mPanic (M := $m) (fun r k => $follow ($mRan ($rImpl r f)) k $mPanic $mOut) (fun s k => $check ($dImpl s) k $mPanic)
        (fun r _ k => by show $follow ($mRan ($rImpl r f)) k $mPanic $mOut = _; rw [$runes:ident r f (by omega)]; rfl)
        (fun s k => by show $check ($dImpl s) k $mPanic = _; rw [$reads:ident s]; rfl) (s := s) (run := $mRun s f)
        (by intro g s0 s1 s2 s3 t0 t1 t2 t3 h; have h : $mStep s f s0 s1 s2 s3 = _ := h; rw [$mRun:ident, h]) h
        (by intro g s0 s1 s2 s3 h; have h : $mStep s f s0 s1 s2 s3 = _ := h; rw [$mRun:ident, h]) s.length 0 moves f (by omega)
      exact this),
    ← `(command| theorem $written (s : Text) (h : Fits $m s) (f : Nat) (hf : 2 * s.length + 1000 ≤ f) : $impl s f = $done ($whole $m s) := by
      have := change_run $a $z $shift $next $done $panic (fun s k => $follow ($ran ($mImpl s f)) k $panic $out) (s := s) (run := $run s f) h.1
        (by intro g s0 s1 s2 s3 s4 t0 t1 t2 t3 t4 h; have h : $step s f s0 s1 s2 s3 s4 = _ := h; rw [$run:ident, h])
        (by intro g s0 s1 s2 s3 s4 x h; have h : $step s f s0 s1 s2 s3 s4 = _ := h; rw [$run:ident, h]) (M := $m)
        (fun no k => by
          show $follow ($ran ($mImpl s f)) k $panic $out = _
          rw [$mapped:ident s (h.2.resolve_left no) f (by omega)]; rfl) s.length 0 (by omega) (Nat.zero_le _) false (by simp) (by simp) f (by omega)
      exact this),
    ← `(command| theorem $refuses (s : Text) (h : ¬ Fits $m s) (most : (s.length : Int) ≤ 9223372036854775807) (f : Nat) (hf : 2 * s.length + 1000 ≤ f) : $impl s f = $panic := by
      have moves : still $m s.length s = false := by
        cases e : still $m s.length s
        · rfl
        · exact absurd ⟨most, .inr (.inr e)⟩ h
      have := change_stuck $a $z $shift $next $done $panic (fun s k => $follow ($ran ($mImpl s f)) k $panic $out) (s := s) (run := $run s f) most
        (by intro g s0 s1 s2 s3 s4 t0 t1 t2 t3 t4 h; have h : $step s f s0 s1 s2 s3 s4 = _ := h; rw [$run:ident, h])
        (fun k => by
          show $follow ($ran ($mImpl s f)) k $panic $out = _
          rw [$stuck:ident s ⟨by have x : ¬ (s.length : Int) ≤ 9223372036854775803 := (fun x => h ⟨most, .inr (.inl x)⟩); omega, most⟩ moves f (by omega)]; rfl)
        (by intro g s0 s1 s2 s3 s4 h; have h : $step s f s0 s1 s2 s3 s4 = _ := h; rw [$run:ident, h]) s.length 0 (by omega)
        (by
          obtain ⟨i, lo, hi, large⟩ := refused h most
          refine ⟨_, List.getElem_mem (show i.toNat < s.length by omega), ?_⟩
          rwa [List.getElem?_eq_getElem (by omega)] at large) false f (by omega)
      exact this)]

elab "link_tolower " n:ident : command => do linkFunction (← links false n.getId)
elab "link_toupper " n:ident : command => do linkFunction (← links true n.getId)
end RuleCase
