import RuleText
import RuleSplit

/- What strings.Join returns.

   Go adds up the lengths of all pieces, and panics if an int cannot hold the
   sum. Then it writes the pieces one after the other. The result is `join`. This
   is proved here once, for a copy of the function as Vergo models it, for pieces
   that Go can join. A proof of a rule has to show that they fit. -/
namespace RuleJoin
open Lean Meta Elab Tactic RuleArithmetic RuleText

/-- The separator and the text for each piece after the first one. -/
def more (sep : Text) (xs : List Text) : Text := (xs.map (sep ++ ·)).flatten

/-- What `strings.Join(xs, sep)` returns. -/
def join (sep : Text) : List Text → Text
  | [] => []
  | x :: xs => x ++ more sep xs

/-- strings.Join does not panic: an int can hold the length of the result, and
one more than the separator for each piece, as Go's first check asks for. -/
def Fits (sep : Text) (xs : List Text) : Prop :=
  ((join sep xs).length : Int) ≤ 9223372036854775807 ∧ ((sep.length : Int) + 1) * ((xs.length : Int) - 1) ≤ 9223372036854775807 ∧
    (xs.length : Int) ≤ 9223372036854775807

theorem more_nil (sep : Text) : more sep [] = [] := rfl
theorem more_cons (sep x : Text) (xs : List Text) : more sep (x :: xs) = sep ++ x ++ more sep xs := by simp [more]
theorem more_append (sep : Text) (xs ys : List Text) : more sep (xs ++ ys) = more sep xs ++ more sep ys := by simp [more]
theorem join_nil (sep : Text) : join sep [] = [] := rfl
theorem join_one (sep x : Text) : join sep [x] = x := by simp [join, more]

def total (xs : List Text) : Nat := (xs.map List.length).sum
theorem total_cons (x : Text) (xs : List Text) : total (x :: xs) = x.length + total xs := by simp [total]

theorem more_length (sep : Text) (xs : List Text) : (more sep xs).length = sep.length * xs.length + total xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [more_cons, total_cons, List.length_append, List.length_append, ih, List.length_cons, Nat.mul_succ]; omega

theorem wrap (x : Int) (h : -9223372036854775808 ≤ x ∧ x < 9223372036854775808) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]

section
variable {S : Type} (next : Bool → Int → Int → Text → Int → List Text → S) (done : Text → S) (panic : S)

/-- One pass of the two loops, as Vergo models them. -/
def goJoin (elems : List Text) (sep : Text) (s0 : Bool) (s1 s2 : Int) (s3 : Text) (s4 : Int) (s5 : List Text) : S :=
  (if s0 then (if (BitVec.ofInt 64 (1 + s1)).toInt < s2 then (if 0 ≤ (BitVec.ofInt 64 (1 + s1)).toInt ∧ (BitVec.ofInt 64 (1 + s1)).toInt < (s5.length
    : Int) then (next true (BitVec.ofInt 64 (1 + s1)).toInt s2 ((s3 ++ sep) ++ ((s5[(BitVec.ofInt 64 (1 + s1)).toInt.toNat]?).getD [])) 0 s5) else
    panic) else (done s3)) else (if (BitVec.ofInt 64 (1 + s2)).toInt < s4 then (if 0 ≤ (BitVec.ofInt 64 (1 + s2)).toInt ∧ (BitVec.ofInt 64 (1 +
    s2)).toInt < (elems.length : Int) then (if (((elems[(BitVec.ofInt 64 (1 + s2)).toInt.toNat]?).getD []).length : Int) > (BitVec.ofInt 64
    (9223372036854775807 - s1)).toInt then panic else (next false (BitVec.ofInt 64 (s1 + (((elems[(BitVec.ofInt 64 (1 + s2)).toInt.toNat]?).getD
    []).length : Int))).toInt (BitVec.ofInt 64 (1 + s2)).toInt ([] : List (BitVec 8)) s4 ([] : List (List (BitVec 8))))) else panic) else (if s1 < 0
    then panic else (if 0 ≤ 0 ∧ 0 < (elems.length : Int) then (if 0 ≤ 1 ∧ 1 ≤ (elems.length : Int) ∧ (elems.length : Int) ≤ (elems.length : Int) then
    (next true (-1) (((elems.take (Int.toNat (elems.length : Int))).drop (Int.toNat 1)).length : Int) (([] : List (BitVec 8)) ++ ((elems[(Int.toNat
    0)]?).getD [])) 0 ((elems.take (Int.toNat (elems.length : Int))).drop (Int.toNat 1))) else panic) else panic))))

/-- What Go does before them. -/
def goStart (elems : List Text) (sep : Text) : S :=
  (if (elems.length : Int) = 0 then (done ([] : List (BitVec 8))) else (if (elems.length : Int) = 1 then (if 0 ≤ 0 ∧ 0 < (elems.length : Int) then
    (done ((elems[(Int.toNat 0)]?).getD [])) else panic) else (if (sep.length : Int) > 0 then (if (BitVec.ofInt 64 ((elems.length : Int) - 1)).toInt ≠
    0 then (if (sep.length : Int) ≥ (BitVec.ofInt 64 (Int.tdiv 9223372036854775807 (BitVec.ofInt 64 ((elems.length : Int) - 1)).toInt)).toInt then
    panic else (next false (BitVec.ofInt 64 (0 + (BitVec.ofInt 64 ((sep.length : Int) * (BitVec.ofInt 64 ((elems.length : Int) -
    1)).toInt)).toInt)).toInt (-1) ([] : List (BitVec 8)) (elems.length : Int) ([] : List (List (BitVec 8))))) else panic) else (next false 0 (-1) ([]
    : List (BitVec 8)) (elems.length : Int) ([] : List (List (BitVec 8)))))))

variable {elems : List Text} {sep : Text} {run : Nat → Bool → Int → Int → Text → Int → List Text → S}
  (goes : ∀ f s0 s1 s2 s3 s4 s5 t0 t1 t2 t3 t4 t5, goJoin next done panic elems sep s0 s1 s2 s3 s4 s5 = next t0 t1 t2 t3 t4 t5 →
    run (f + 1) s0 s1 s2 s3 s4 s5 = run f t0 t1 t2 t3 t4 t5)
  (ends : ∀ f s0 s1 s2 s3 s4 s5 r, goJoin next done panic elems sep s0 s1 s2 s3 s4 s5 = done r → run (f + 1) s0 s1 s2 s3 s4 s5 = done r)
include goes ends

/-- The loop that writes the pieces. -/
theorem write (rest : List Text) (size : rest.length < 9223372036854775807) (k i : Nat) (h : i + k = rest.length) (text : Text) (f : Nat) (hf : k < f) :
    run f true ((i : Int) - 1) rest.length text 0 rest = done (text ++ more sep (rest.drop i)) := by
  have w : (BitVec.ofInt 64 (1 + ((i : Int) - 1))).toInt = (i : Int) := by rw [wrap _ (by omega)]; omega
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  induction k generalizing i text f with
  | zero =>
    refine ends _ _ _ _ _ _ _ _ ?_
    rw [goJoin, if_pos rfl, w, if_neg (by omega), List.drop_eq_nil_of_le (by omega), more_nil, List.append_nil]
  | succ k ih =>
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    refine (goes _ _ _ _ _ _ _ true (i : Int) rest.length (text ++ sep ++ (rest[i]?).getD []) 0 rest ?_).trans ?_
    · rw [goJoin, if_pos rfl, w, if_pos (by omega), if_pos (by omega), Int.toNat_natCast]
    · have := ih (i + 1) (by omega) (text ++ sep ++ (rest[i]?).getD []) (by rw [wrap _ (by omega)]; omega) f (by omega)
      rw [show ((i + 1 : Nat) : Int) - 1 = i by omega] at this
      rw [this, List.drop_eq_getElem_cons (show i < rest.length by omega), more_cons, List.getElem?_eq_getElem (by omega)]
      simp only [Option.getD_some, List.append_assoc]

omit ends in
/-- The loop that adds up the lengths. -/
theorem count (some : 0 < elems.length) (size : elems.length ≤ 9223372036854775807) (k i : Nat) (h : i + k = elems.length) (n : Nat)
    (hn : n + total (elems.drop i) ≤ 9223372036854775807) (f : Nat) (hf : k < f) :
    run f false n ((i : Int) - 1) [] elems.length [] = run (f - k - 1) true (-1) (elems.drop 1).length ((elems[0]?).getD []) 0 (elems.drop 1) := by
  have w : (BitVec.ofInt 64 (1 + ((i : Int) - 1))).toInt = (i : Int) := by rw [wrap _ (by omega)]; omega
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  induction k generalizing i n f with
  | zero =>
    refine goes _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
    rw [goJoin, if_neg Bool.false_ne_true, w, if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
    simp only [Int.toNat_natCast, List.take_length, List.nil_append]
    rfl
  | succ k ih =>
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have cut : elems.drop i = elems[i] :: elems.drop (i + 1) := List.drop_eq_getElem_cons ..
    rw [cut, total_cons] at hn
    refine (goes _ _ _ _ _ _ _ false ((n + (elems[i]).length : Nat) : Int) (i : Int) [] elems.length [] ?_).trans ?_
    · rw [goJoin, if_neg Bool.false_ne_true, w, if_pos (by omega), if_pos (by omega), Int.toNat_natCast, List.getElem?_eq_getElem (by omega), Option.getD_some,
        wrap _ (by omega), if_neg (by omega), wrap _ (by omega)]
      rfl
    · have := ih (i + 1) (by omega) (n + (elems[i]).length) (by omega) (by rw [wrap _ (by omega)]; omega) f (by omega)
      rw [show ((i + 1 : Nat) : Int) - 1 = i by omega] at this
      rw [this]
      congr 1; omega

omit goes ends in
theorem start (fits : Fits sep elems) : (elems.length < 2 ∧ goStart next done panic elems sep = done (join sep elems)) ∨
    (2 ≤ elems.length ∧ elems.length ≤ 9223372036854775807 ∧ ∃ n : Nat, n + total elems ≤ 9223372036854775807 ∧
      goStart next done panic elems sep = next false n (-1) [] elems.length []) := by
  match elems with
  | [] => exact .inl ⟨by simp, rfl⟩
  | [x] => exact .inl ⟨by simp, by simp [goStart, join_one]⟩
  | x :: y :: xs =>
    have ⟨a, b, c⟩ := fits
    generalize e : x :: y :: xs = elems at *
    obtain ⟨m, hm⟩ : ∃ m, elems.length = m + 2 := ⟨xs.length, by rw [← e]; rfl⟩
    have len : (join sep elems).length = sep.length * (m + 1) + total elems := by
      rw [← e] at hm ⊢
      simp only [List.length_cons] at hm
      rw [join, List.length_append, more_length, total_cons x, List.length_cons, show xs.length = m by omega]
      omega
    rw [len] at a
    have b : (sep.length + 1) * (m + 1) ≤ 9223372036854775807 := by
      rw [show ((elems.length : Int) - 1) = ((m + 1 : Nat) : Int) by omega, show ((sep.length : Int) + 1) = ((sep.length + 1 : Nat) : Int) by omega,
        ← Int.natCast_mul] at b
      omega
    have b' : sep.length * (m + 1) + (m + 1) ≤ 9223372036854775807 := by rwa [Nat.add_mul, Nat.one_mul] at b
    refine .inr ⟨by omega, by omega, sep.length * (m + 1), by omega, ?_⟩
    have w : (BitVec.ofInt 64 ((elems.length : Int) - 1)).toInt = ((m + 1 : Nat) : Int) := by rw [wrap _ (by omega)]; omega
    rw [goStart, if_neg (by omega), if_neg (by omega)]
    by_cases z : sep.length = 0
    · rw [if_neg (by omega), z, Nat.zero_mul]; rfl
    · have q : sep.length < 9223372036854775807 / (m + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr b
      have q' : 9223372036854775807 / (m + 1) ≤ 9223372036854775807 := Nat.div_le_self ..
      have d : Int.tdiv 9223372036854775807 ((m + 1 : Nat) : Int) = ((9223372036854775807 / (m + 1) : Nat) : Int) := rfl
      have p : (sep.length : Int) * ((m + 1 : Nat) : Int) = ((sep.length * (m + 1) : Nat) : Int) := (Int.natCast_mul ..).symm
      rw [if_pos (by omega), w, if_pos (by omega), d, wrap ((9223372036854775807 / (m + 1) : Nat) : Int) (by omega), if_neg (by omega), p,
        wrap ((sep.length * (m + 1) : Nat) : Int) (by omega), Int.zero_add, wrap _ (by omega)]

/-- Go's strings.Join returns `join`. -/
theorem joins (fits : Fits sep elems) (whole : Nat → S)
    (h1 : ∀ f r, goStart next done panic elems sep = done r → whole f = done r)
    (h2 : ∀ f t0 t1 t2 t3 t4 t5, goStart next done panic elems sep = next t0 t1 t2 t3 t4 t5 → whole f = run f t0 t1 t2 t3 t4 t5)
    (f : Nat) (hf : 2 * elems.length + 2 ≤ f) : whole f = done (join sep elems) := by
  rcases start next done panic fits with ⟨_, e⟩ | ⟨some, size, n, hn, e⟩
  · exact h1 _ _ e
  · rw [h2 _ _ _ _ _ _ _ e]
    have := count next done panic goes (by omega) size elems.length 0 (by omega) n (by simpa using hn) f (by omega)
    rw [show ((0 : Nat) : Int) - 1 = -1 from rfl] at this
    rw [this]
    have := write next done panic goes ends (elems.drop 1) (by simp; omega) (elems.drop 1).length 0 (by omega) ((elems[0]?).getD []) (f - elems.length - 1) (by simp; omega)
    rw [show ((0 : Nat) : Int) - 1 = -1 from rfl] at this
    rw [this]
    match elems, some with
    | x :: xs, _ => rfl
end

/-! ### Rules about the result -/

theorem join_two (sep x y : Text) (xs : List Text) : join sep (x :: y :: xs) = join sep ((x ++ sep ++ y) :: xs) := by
  simp [join, more_cons]

theorem join_length (sep : Text) (xs : List Text) : (sep.length : Int) * ((xs.length : Int) - 1) ≤ (join sep xs).length ∧
    ((xs.length : Int) ≤ 1 ∨ (join sep xs).length = sep.length * ((xs.length : Int) - 1) + total xs) := by
  match xs with
  | [] => exact ⟨by simp [join], .inl (by simp)⟩
  | x :: xs =>
    have : ((x :: xs).length : Int) - 1 = xs.length := by simp
    rw [this, join, List.length_append, more_length, total_cons, ← Int.natCast_mul]
    omega

theorem join_first (sep : Text) (xs : List Text) : ∃ t, join sep xs = (xs[0]?).getD [] ++ t := by
  cases xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs => exact ⟨_, rfl⟩
theorem join_last (sep : Text) (xs : List Text) : ∃ t, join sep xs = t ++ (xs[xs.length - 1]?).getD [] := by
  rcases List.eq_nil_or_concat xs with e | ⟨ys, x, e⟩
  · subst e; exact ⟨[], rfl⟩
  · subst e
    match ys with
    | [] => exact ⟨[], by simp [join_one]⟩
    | y :: ys => exact ⟨y ++ more sep ys ++ sep, by simp [join, more_append, more_cons, more_nil]⟩

theorem piece_le (xs : List Text) (i : Nat) : ((xs[i]?).getD []).length ≤ total xs := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp [total_cons]
    | succ i => have := ih i; simp only [List.getElem?_cons_succ, total_cons]; omega
/-- Every piece is in the result. -/
theorem join_piece (sep : Text) (xs : List Text) (i : Nat) : ((xs[i]?).getD []).length ≤ (join sep xs).length := by
  match xs with
  | [] => simp
  | x :: xs =>
    have := piece_le (x :: xs) i
    rw [join, List.length_append, more_length]; rw [total_cons] at this; omega

/-- Texts of at most `m` bytes fit if there are few enough of them. -/
theorem fits_few (sep : Text) (xs : List Text) (m : Nat) {a n : Int} (h : ∀ i : Nat, ((xs[i]?).getD []).length ≤ m)
    (ha : (sep.length : Int) ≤ a) (hn : (xs.length : Int) ≤ n) (limit : (a + 1 + m) * n ≤ 9223372036854775807) : Fits sep xs := by
  have few : ((sep.length : Int) + 1 + m) * xs.length ≤ 9223372036854775807 := by
    have : (sep.length : Int) + 1 + m ≤ a + 1 + m := by omega
    exact Int.le_trans (Int.mul_le_mul this hn (by omega) (by omega)) limit
  have most : total xs ≤ m * xs.length := by
    clear few hn
    induction xs with
    | nil => simp [total]
    | cons x xs ih =>
      have a := h 0
      have := ih (fun i => h (i + 1))
      rw [total_cons, List.length_cons, Nat.mul_succ]
      simp only [List.getElem?_cons_zero, Option.getD_some] at a; omega
  have size : (join sep xs).length ≤ sep.length * xs.length + total xs := by
    cases xs with
    | nil => simp [join]
    | cons x xs => rw [join, List.length_append, more_length, total_cons, List.length_cons, Nat.mul_succ]; omega
  have few' : (sep.length + 1 + m) * xs.length ≤ 9223372036854775807 := by
    rw [show (sep.length : Int) + 1 + m = ((sep.length + 1 + m : Nat) : Int) by omega, ← Int.natCast_mul] at few; omega
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at few'
  refine ⟨by omega, ?_, by omega⟩
  rw [Int.mul_sub, Int.add_mul, ← Int.natCast_mul]; omega

/-- Joining the parts of a text that was split at the same separator gives the text. -/
theorem join_split (c : BitVec 8) (k : Nat) (s : Text) : join [c] (RuleSplit.pieces c k s) = s := by
  induction k generalizing s with
  | zero => exact join_one ..
  | succ k ih =>
    by_cases h : c ∈ s
    · have whole := (RuleSplit.cut c s h).1
      have rest := ih (RuleSplit.after c s)
      have some := RuleSplit.pieces_some c k (RuleSplit.after c s)
      rw [RuleSplit.pieces, if_pos h]
      generalize RuleSplit.pieces c k (RuleSplit.after c s) = parts at *
      match parts, some with
      | y :: ys, _ =>
        rw [join] at rest ⊢
        rw [more_cons]; conv => rhs; rw [← whole, ← rest]
        simp
    · rw [RuleSplit.pieces, if_neg h]; exact join_one ..
theorem fits_pieces (c : BitVec 8) (k : Nat) (s : Text) (h : (s.length : Int) ≤ 4611686018427387903) : Fits [c] (RuleSplit.pieces c k s) := by
  have := RuleSplit.pieces_most c k s
  refine ⟨by rw [join_split]; omega, ?_, by omega⟩
  simp only [List.length_cons, List.length_nil]; omega

/-! ### Joining parts of which one has changed -/

theorem total_set (xs : List Text) (i : Nat) (x : Text) : total (xs.set i x) ≤ total xs + x.length := by
  induction xs generalizing i with
  | nil => simp [total]
  | cons y ys ih =>
    cases i with
    | zero => rw [List.set_cons_zero, total_cons, total_cons]; omega
    | succ i => rw [List.set_cons_succ, total_cons, total_cons]; have := ih i; omega
theorem join_size (sep : Text) {xs : List Text} (some : xs ≠ []) : (join sep xs).length = sep.length * (xs.length - 1) + total xs := by
  match xs with
  | x :: xs => rw [join, List.length_append, more_length, total_cons, List.length_cons, Nat.add_sub_cancel]; omega
theorem fits_set (c : BitVec 8) (k : Nat) (s : Text) (i : Nat) (x : Text) (h : (s.length : Int) ≤ 2305843009213693951)
    (hx : (x.length : Int) ≤ 2305843009213693951) : Fits [c] ((RuleSplit.pieces c k s).set i x) := by
  have most := RuleSplit.pieces_most c k s
  have some : RuleSplit.pieces c k s ≠ [] := by
    have := RuleSplit.pieces_some c k s
    intro e; rw [e] at this; simp at this
  have whole := join_size [c] some
  have now := join_size [c] (xs := (RuleSplit.pieces c k s).set i x) (by simpa using some)
  have more := total_set (RuleSplit.pieces c k s) i x
  rw [join_split] at whole
  rw [List.length_set] at now
  refine ⟨by omega, ?_, by rw [List.length_set]; omega⟩
  simp only [List.length_cons, List.length_nil, List.length_set]; omega

/-- A new first piece starts the result. -/
theorem join_new_first (sep : Text) {xs : List Text} (x : Text) (some : 0 < xs.length) : ∃ t, join sep (xs.set 0 x) = x ++ t := by
  match xs with
  | y :: ys => exact ⟨_, rfl⟩

theorem new_first_le (sep : Text) (xs : List Text) (x : Text) : xs.length = 0 ∨ x.length ≤ (join sep (xs.set 0 x)).length := by
  rcases Nat.eq_zero_or_pos xs.length with h | h
  · exact .inl h
  · obtain ⟨t, e⟩ := join_new_first sep x h
    exact .inr (by rw [e, List.length_append]; omega)

/-! ### Joining a part of a list -/

theorem total_append (xs ys : List Text) : total (xs ++ ys) = total xs + total ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [List.cons_append, total_cons, total_cons, ih, Nat.add_assoc]
theorem fits_less {sep : Text} {xs ys : List Text} (fits : Fits sep xs) (few : ys.length ≤ xs.length) (small : total ys ≤ total xs) : Fits sep ys := by
  match ys with
  | [] => exact ⟨by simp [join], by simp only [List.length_nil]; omega, by simp⟩
  | y :: ys =>
    match xs with
    | [] => simp at few
    | x :: xs =>
      obtain ⟨a, b, c⟩ := fits
      simp only [List.length_cons] at few b c
      rw [join, List.length_append, more_length] at a
      rw [total_cons, total_cons] at small
      have most : sep.length * ys.length ≤ sep.length * xs.length := Nat.mul_le_mul_left _ (by omega)
      refine ⟨by rw [join, List.length_append, more_length]; omega, ?_, by simp only [List.length_cons]; omega⟩
      simp only [List.length_cons]
      refine Int.le_trans (Int.mul_le_mul_of_nonneg_left ?_ (by omega)) b
      omega
theorem fits_take {sep : Text} {xs : List Text} (n : Nat) (h : Fits sep xs) : Fits sep (xs.take n) := by
  refine fits_less h (by rw [List.length_take]; omega) ?_
  have := total_append (xs.take n) (xs.drop n)
  rw [List.take_append_drop] at this; omega
theorem fits_drop {sep : Text} {xs : List Text} (n : Nat) (h : Fits sep xs) : Fits sep (xs.drop n) := by
  refine fits_less h (by rw [List.length_drop]; omega) ?_
  have := total_append (xs.take n) (xs.drop n)
  rw [List.take_append_drop] at this; omega

theorem join_append (sep : Text) {xs ys : List Text} (hx : xs ≠ []) (hy : ys ≠ []) : join sep (xs ++ ys) = join sep xs ++ sep ++ join sep ys := by
  match xs, ys, hx, hy with
  | x :: xs, y :: ys, _, _ => simp [join, more_append, more_cons]

/-- The first pieces of a list, joined, start the whole list, joined. -/
theorem join_starts (sep : Text) (xs : List Text) (n : Nat) : ∃ t, join sep xs = join sep (xs.take n) ++ t := by
  by_cases a : xs.take n = []
  · exact ⟨join sep xs, by rw [a]; rfl⟩
  · by_cases b : xs.drop n = []
    · refine ⟨[], ?_⟩
      have := List.take_append_drop n xs
      rw [b, List.append_nil] at this
      rw [this, List.append_nil]
    · exact ⟨sep ++ join sep (xs.drop n), by conv => lhs; rw [← List.take_append_drop n xs]
                                             rw [join_append sep a b, List.append_assoc]⟩
/-- The same with a part of the next piece. -/
theorem join_starts_more (sep : Text) (xs : List Text) (n m : Nat) (some : 0 < n) (more : n < xs.length) :
    ∃ t, join sep xs = join sep (xs.take n) ++ sep ++ ((xs[n]?).getD []).take m ++ t := by
  have a : xs.take n ≠ [] := by intro h; have := congrArg List.length h; simp only [List.length_take, List.length_nil] at this; omega
  have b : xs.drop n ≠ [] := by intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this; omega
  obtain ⟨t, h⟩ := join_first sep (xs.drop n)
  rw [List.getElem?_drop, Nat.add_zero] at h
  refine ⟨((xs[n]?).getD []).drop m ++ t, ?_⟩
  conv => lhs; rw [← List.take_append_drop n xs]
  rw [join_append sep a b, h]
  conv => lhs; rw [← List.take_append_drop m ((xs[n]?).getD [])]
  simp only [List.append_assoc]
/-- Both for a text that was split at the same separator. -/
theorem split_starts (c : BitVec 8) (k : Nat) (s : Text) (n : Nat) : ∃ t, s = join [c] ((RuleSplit.pieces c k s).take n) ++ t := by
  have := join_starts [c] (RuleSplit.pieces c k s) n; rwa [join_split] at this
theorem split_starts_more (c : BitVec 8) (k : Nat) (s : Text) (n m : Nat) (some : 0 < n) (more : n < (RuleSplit.pieces c k s).length) :
    ∃ t, s = join [c] ((RuleSplit.pieces c k s).take n) ++ [c] ++ (((RuleSplit.pieces c k s)[n]?).getD []).take m ++ t := by
  have := join_starts_more [c] (RuleSplit.pieces c k s) n m some more; rwa [join_split] at this

/-- The first pieces of a text, joined, are not longer than the text. There is
also room for the next piece. -/
theorem split_room (c : BitVec 8) (k : Nat) (s : Text) (n : Nat) :
    (join [c] ((RuleSplit.pieces c k s).take n)).length ≤ s.length ∧
      (n = 0 ∨ (RuleSplit.pieces c k s).length ≤ n ∨
        (join [c] ((RuleSplit.pieces c k s).take n)).length + 1 + (((RuleSplit.pieces c k s)[n]?).getD []).length ≤ s.length) := by
  constructor
  · obtain ⟨t, h⟩ := split_starts c k s n
    have := congrArg List.length h
    rw [List.length_append] at this; omega
  · by_cases some : n = 0
    · exact .inl some
    · by_cases more : (RuleSplit.pieces c k s).length ≤ n
      · exact .inr (.inl more)
      · obtain ⟨t, h⟩ := split_starts_more c k s n (((RuleSplit.pieces c k s)[n]?).getD []).length (by omega) (by omega)
        have := congrArg List.length h
        simp only [List.length_append, List.length_cons, List.length_nil, List.take_length] at this
        exact .inr (.inr (by omega))

/-- Add what is known about each result. -/
elab "join_facts" : tactic => do
  evalTactic (← `(tactic| try simp only [Fits, join_nil, join_one, join_two, List.length_append, List.length_cons, List.length_nil] at *))
  let all ← allTerms
  let mut found := false
  for e in all do
    let (``join, #[sep, xs]) := e.getAppFnArgs | continue
    if e.hasLooseBVars then continue
    found := true
    learn do
      let proof := mkApp2 (mkConst ``join_length) sep xs
      let type ← inferType proof
      -- The length of a constant is a number.
      let size ← mkAppM ``List.length #[sep]
      let some (_, bytes) := sep.listLit? | return proof
      mkExpectedTypeHint proof (type.replace fun x => if x == size then some (toExpr bytes.length) else none)
    if let (``List.take, #[_, n, parts]) := xs.getAppFnArgs then
      if let (``RuleSplit.pieces, #[c, k, s]) := parts.getAppFnArgs then
        if sep.listLit?.any (·.2 == [c]) then learn (return mkApp4 (mkConst ``split_room) c k s n)
    if let (``List.set, #[_, parts, i, x]) := xs.getAppFnArgs then
      if ← withMainContext <| isDefEq i (mkNatLit 0) then
        learn do
          let size ← mkAppM ``List.length #[x]
          let n := match x.listLit? with | some (_, bytes) => toExpr bytes.length | none => size
          let none' ← mkEq (← mkAppM ``List.length #[parts]) (mkNatLit 0)
          mkExpectedTypeHint (mkApp3 (mkConst ``new_first_le) sep parts x) (mkOr none' (← mkLe n (← mkAppM ``List.length #[e])))
    for x in all do
      let (``Option.getD, #[_, get, _]) := x.getAppFnArgs | continue
      let (``GetElem?.getElem?, #[_, _, _, _, _, l, i]) := get.getAppFnArgs | continue
      if l == xs && !i.hasLooseBVars then learn (return mkApp3 (mkConst ``join_piece) sep xs i)
  unless found do throwError "no result"

/-- Prove that Go can join the texts. -/
syntax "join_fits" : tactic
elab_rules : tactic | `(tactic| join_fits) => do
  let (``Fits, #[sep, xs]) := (← instantiateMVars (← getMainTarget)).getAppFnArgs | throwError "another goal"
  if (← instantiateMVars xs).isAppOfArity ``List.take 3 || (← instantiateMVars xs).isAppOfArity ``List.drop 3 then
    -- If all pieces fit, a part of them does.
    let saved ← saveState
    try
      evalTactic (← `(tactic| (first | refine fits_take _ ?_ | refine fits_drop _ ?_) <;> join_fits))
      return
    catch _ => saved.restore
  if (← instantiateMVars xs).listLit?.isSome then
    evalTactic (← `(tactic| (
      simp only [Fits, join_nil, join_one, join_two, List.length_append, List.length_cons, List.length_nil]
      omega)))
  else if (← instantiateMVars xs).isAppOf ``RuleSplit.pieces then
    evalTactic (← `(tactic| (refine fits_pieces _ _ _ ?_; omega)))
  else if let (``List.set, #[_, parts, _, _]) := (← instantiateMVars xs).getAppFnArgs then
    unless parts.isAppOf ``RuleSplit.pieces do throwError "no limit"
    evalTactic (← `(tactic| (refine fits_set _ _ _ _ _ ?_ ?_ <;> first | omega | (simp only [List.length_cons, List.length_nil]; omega))))
  else
    let numbers := (← allTerms).filterMap number? |>.filter fun n => 0 ≤ n && n < 4611686018427387904
    let numbers := (numbers.foldl (fun ns n => if ns.contains n then ns else ns.push n) #[]).qsort (· < ·)
    let size (e : Expr) : TacticM Expr := withMainContext do mkAppOptM ``Nat.cast #[mkConst ``Int, none, ← mkAppM ``List.length #[e]]
    let short ← match sep.listLit? with
      | some (_, bytes) => pure (some (mkApp (mkConst ``Int.le_refl) (toExpr (bytes.length : Int))))
      | none => bound? true (← size sep) numbers
    let (some a, some n) := (short, ← bound? true (← size xs) numbers) | throwError "no limit"
    let (a, n) ← withMainContext do return (← Term.exprToSyntax a, ← Term.exprToSyntax n)
    for m in numbers do
      let saved ← saveState
      try
        evalTactic (← `(tactic| (
          refine fits_few _ _ $(quote m.toNat) ?_ $a $n (by decide)
          intro i
          rcases Nat.lt_or_ge i ($(← withMainContext <| Term.exprToSyntax xs)).length with h | h
          · (try simp only [Int.reduceAdd, Int.reduceNeg, BitVec.reduceOfInt, BitVec.reduceToInt] at *)
            seen_facts; omega
          · rw [List.getElem?_eq_none h]; exact Nat.zero_le _)))
        return
      catch _ => saved.restore
    throwError "no limit"

theorem before (n : Nat) : Int.toNat ((n : Int) - 1) = n - 1 := by omega
theorem last_part (t x : Text) (n : Nat) (h : n = t.length) : (t ++ x).drop n = x := by rw [h, List.drop_left]

theorem starts {s r r' t : Text} {n : Nat} (h : s = r' ++ t) (same : r = r') (size : n = r'.length) : s.take n = r := by
  rw [h, size, List.take_left, same]

/-- Prove that a text starts with some of its parts, joined again. -/
elab "split_starts" : tactic => do
  let all ← allTerms
  for e in all do
    let (``join, #[_, part]) := e.getAppFnArgs | continue
    let (``List.take, #[_, n, parts]) := part.getAppFnArgs | continue
    let (``RuleSplit.pieces, #[c, k, s]) := parts.getAppFnArgs | continue
    if e.hasLooseBVars then continue
    let next := all.findSome? fun x => do
      let (``List.take, #[_, m, y]) := x.getAppFnArgs | none
      if !x.hasLooseBVars && (y.find? (· == parts)).isSome && (y.isAppOf ``Option.getD) then some m else none
    let (c, k, s, n) ← withMainContext do return (← Term.exprToSyntax c, ← Term.exprToSyntax k, ← Term.exprToSyntax s, ← Term.exprToSyntax n)
    match next with
    | some m =>
      let m ← withMainContext <| Term.exprToSyntax m
      evalTactic (← `(tactic| obtain ⟨_, h⟩ := split_starts_more $c $k $s $n $m (by omega) (by omega); refine starts h ?_ ?_))
    | none => evalTactic (← `(tactic| obtain ⟨_, h⟩ := split_starts $c $k $s $n; refine starts h ?_ ?_))
    evalTactic (← `(tactic| (
      · first | rfl | simp only [List.append_assoc]
      · first
        | (simp only [List.length_append, List.length_cons, List.length_nil, List.length_take]; done)
        | ((try simp only [List.length_append, List.length_cons, List.length_nil, List.length_take]); omega))))
    return
  throwError "no parts"

/-- Prove a goal about a result whose first piece is new. -/
elab "new_first" : tactic => do
  evalTactic (← `(tactic| try simp only [Int.toNat_zero, Int.toNat_natCast, List.drop_zero] at *))
  for e in ← allTerms do
    let (``join, #[sep, parts]) := e.getAppFnArgs | continue
    let (``List.set, #[_, xs, i, x]) := parts.getAppFnArgs | continue
    if e.hasLooseBVars || i.nat? != some 0 then continue
    let (sep, xs, x) ← withMainContext do return (← Term.exprToSyntax sep, ← Term.exprToSyntax xs, ← Term.exprToSyntax x)
    evalTactic (← `(tactic| (
      obtain ⟨t, h⟩ := join_new_first $sep (xs := $xs) $x (by omega)
      generalize join $sep (List.set $xs 0 $x) = text at *
      subst h
      first | rw [List.take_left] | (simp; done) | (simp_all; done) | (simp_all; omega))))
    return
  throwError "no new piece"

/-- Prove a goal about how a result starts and ends. -/
elab "join_rule" : tactic => do
  let saved ← saveState
  try
    evalTactic (← `(tactic| (
      (try simp only [decide_eq_true_eq, Int.toNat_zero, List.drop_zero] at *)
      split_starts)))
    return
  catch _ => saved.restore
  try
    evalTactic (← `(tactic| new_first))
    return
  catch _ => saved.restore
  let some e := (← allTerms).find? fun e => e.isAppOfArity ``join 2 && !e.hasLooseBVars | throwError "no result"
  let (sep, xs) ← withMainContext do return (← Term.exprToSyntax (e.getArg! 0), ← Term.exprToSyntax e.appArg!)
  evalTactic (← `(tactic| (
    -- The size of one number can depend on that of another one.
    iterate 2 (try simp (discharger := omega) only [Fits, wrap, before, Int.toNat_zero, Int.toNat_natCast, List.drop_zero, List.take_length, ge_iff_le, gt_iff_lt] at *)
    first
    | (obtain ⟨t, h⟩ := join_first $sep $xs
       generalize join $sep $xs = text at *
       subst h
       first | (simp; done) | (simp_all; done))
    | (obtain ⟨t, h⟩ := join_last $sep $xs
       generalize join $sep $xs = text at *
       subst h
       first | (apply last_part; rw [List.length_append]; omega) | (simp_all; done)))))

open Command in
/-- Show that the function `n` in a model is strings.Join. -/
elab "link_join " n:ident : command => do
  let #[impl, entry, run, step, next, done, panic, written] := idents n.getId
    #["implementation", "entry", "run", "step", "Step.next", "Step.done", "Step.panic", "written"] | return
  linkFunction #[← `(command|
    theorem $written (xs : List Text) (sep : Text) (h : Fits sep xs) (f : Nat) (hf : 2 * xs.length + 2 ≤ f) :
        $impl xs sep f = $done (join sep xs) := by
      refine joins $next $done $panic (run := $run xs sep) ?_ ?_ h ($impl xs sep) ?_ ?_ f hf
      · intro f s0 s1 s2 s3 s4 s5 t0 t1 t2 t3 t4 t5 h
        have h : $step xs sep s0 s1 s2 s3 s4 s5 = _ := h
        rw [$run:ident, h]
      · intro f s0 s1 s2 s3 s4 s5 r h
        have h : $step xs sep s0 s1 s2 s3 s4 s5 = _ := h
        rw [$run:ident, h]
      · intro f r h
        have h : $entry xs sep = _ := h
        rw [$impl:ident, h]
      · intro f t0 t1 t2 t3 t4 t5 h
        have h : $entry xs sep = _ := h
        rw [$impl:ident, h])]

end RuleJoin
