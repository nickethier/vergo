import RuleText
import RuleRune
import RuleSplit

/- What strings.Fields returns.

   Go first looks at every byte. It counts the parts of an ASCII string and cuts
   them out in a second pass. For any other string it calls strings.FieldsFunc
   with unicode.IsSpace, which notes where each part starts and ends. Both ways
   return `fields`. This is proved here once, for copies of the functions as Vergo
   models them. The function never panics. -/
namespace RuleFields
open Lean Meta Elab Tactic RuleArithmetic RuleText RuleRune

/-- White space as unicode.IsSpace defines it. -/
def space (r : Nat) : Bool := decide (9 ≤ r ∧ r ≤ 13 ∨ r = 32 ∨ r = 133 ∨ r = 160 ∨ r = 5760 ∨ 8192 ≤ r ∧ r ≤ 8202 ∨ r = 8232 ∨ r = 8233 ∨ r = 8239 ∨ r = 8287 ∨ r = 12288)
/-- White space in ASCII. -/
def one (a : Nat) : Bool := decide (9 ≤ a ∧ a ≤ 13 ∨ a = 32)

/-- The part that is not yet complete at the end `e`, if there is one. -/
def close (st : Option Nat) (e : Nat) : List (Nat × Nat) := match st with | some b => [(b, e)] | none => []

/-- Where the parts of `s` from the byte `i` on start and end. The current part
started at `st`. The first number is at least the number of characters left. -/
def spans (s : Text) : Nat → Nat → Option Nat → List (Nat × Nat)
  | 0, _, st => close st s.length
  | n + 1, i, st =>
    if i < s.length then
      if space (decode (s.drop i)).1 then close st i ++ spans s n (i + (decode (s.drop i)).2) none
      else spans s n (i + (decode (s.drop i)).2) (some (st.getD i))
    else close st s.length

def slice (s : Text) (p : Nat × Nat) : Text := (s.take p.2).drop p.1

/-- What `strings.Fields(s)` returns. -/
def fields (s : Text) : List Text := (spans s s.length 0 none).map (slice s)

/-! ### Facts about the parts -/

theorem nth_drop' (s : Text) (i j : Nat) : nth (s.drop i) j = nth s (i + j) := nth_drop s i j

/-- Only a character of one byte has an ASCII byte. -/
theorem decode_ascii_byte (s : Text) (h : 0 < s.length) (j : Nat) (hj : j < (decode s).2) (small : nth s j < 128) : j = 0 ∧ decode s = (nth s 0, 1) := by
  rw [decode_nth s h] at hj ⊢
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ 4 ≤ j := by omega
  repeat' split at hj
  all_goals (simp only [] at hj; rcases cases with rfl | rfl | rfl | rfl | c <;> first | (exact ⟨rfl, by rw [if_pos small]⟩) | (exfalso; omega))

theorem decode_small (s : Text) (h : 0 < s.length) (small : nth s 0 < 128) : decode s = (nth s 0, 1) := by
  rw [decode_nth s h, if_pos small]

theorem space_one (a : Nat) (h : a < 128) : space a = one a := by unfold space one; rw [decide_eq_decide]; omega

/-- The bytes from `b` to `e` are none of ASCII white space. -/
def Clean (s : Text) (b e : Nat) : Prop := ∀ j, b ≤ j → j < e → one (nth s j) = false

theorem spans_facts (s : Text) (n i : Nat) (st : Option Nat) (hi : i ≤ s.length) (hn : s.length - i ≤ n)
    (hst : ∀ b, st = some b → b < i ∧ Clean s b i) :
    (spans s n i st).length + i ≤ s.length + (if st.isSome then 1 else 0) ∧
    ∀ p ∈ spans s n i st, p.1 < p.2 ∧ p.2 ≤ s.length ∧ Clean s p.1 p.2 := by
  have ended (e : i = s.length) : (close st s.length).length + i ≤ s.length + (if st.isSome then 1 else 0) ∧
      ∀ p ∈ close st s.length, p.1 < p.2 ∧ p.2 ≤ s.length ∧ Clean s p.1 p.2 := by
    cases st with
    | none => simp [close]; omega
    | some b =>
      have := hst b rfl
      refine ⟨by simp [close]; omega, fun p hp => ?_⟩
      simp only [close, List.mem_singleton] at hp; subst hp
      exact ⟨by omega, Nat.le_refl _, by rw [← e]; exact this.2⟩
  induction n generalizing i st with
  | zero => exact ended (by omega)
  | succ n ih =>
    rw [spans]
    split
    · rename_i lt
      have size := decode_size (s.drop i) (by rw [List.length_drop]; omega)
      rw [List.length_drop] at size
      split
      · have := ih (i + (decode (s.drop i)).2) none (by omega) (by omega) (by simp) (by
          intro e; simp [close]; omega)
        cases st with
        | none => 
          simp only [close, List.nil_append, Option.isSome_none, Bool.false_eq_true, if_false] at this ⊢
          exact ⟨by omega, this.2⟩
        | some b =>
          have h := hst b rfl
          simp only [close, List.length_append, List.length_singleton, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, if_false, if_true] at this ⊢
          refine ⟨by omega, fun p hp => ?_⟩
          rcases List.mem_append.mp hp with hp | hp
          · simp only [List.mem_singleton] at hp; subst hp
            exact ⟨h.1, by omega, h.2⟩
          · exact this.2 p hp
      · rename_i no
        have clean : ∀ j, i ≤ j → j < i + (decode (s.drop i)).2 → one (nth s j) = false := by
          intro j h1 h2
          cases o : one (nth s j) with
          | false => rfl
          | true =>
            exfalso
            have small : nth s j < 128 := by simp only [one, decide_eq_true_eq] at o; omega
            have e : nth (s.drop i) (j - i) = nth s j := by rw [nth_drop]; congr 1; omega
            have d := decode_ascii_byte (s.drop i) (by rw [List.length_drop]; omega) (j - i) (by omega) (by rw [e]; exact small)
            have z : nth (s.drop i) 0 = nth s j := by rw [← e, d.1]
            rw [d.2] at no
            exact no (by simp only []; rw [z, space_one _ small]; exact o)
        have facts : ∀ b, some (st.getD i) = some b → b < i + (decode (s.drop i)).2 ∧ Clean s b (i + (decode (s.drop i)).2) := by
          intro b hb
          cases st with
          | none =>
            simp only [Option.getD_none, Option.some.injEq] at hb; subst hb
            exact ⟨by omega, clean⟩
          | some a =>
            simp only [Option.getD_some, Option.some.injEq] at hb; subst hb
            have h := hst a rfl
            refine ⟨by omega, fun j h1 h2 => ?_⟩
            by_cases k : j < i
            · exact h.2 j h1 k
            · exact clean j (by omega) h2
        have := ih (i + (decode (s.drop i)).2) (some (st.getD i)) (by omega) (by omega) facts (by
          intro e
          have f := facts _ rfl
          refine ⟨by simp [close]; omega, fun p hp => ?_⟩
          simp only [close, List.mem_singleton] at hp; subst hp
          exact ⟨by rw [← e]; exact f.1, Nat.le_refl _, by rw [← e]; exact f.2⟩)
        simp only [Option.isSome_some, if_true] at this
        exact ⟨by split <;> omega, this.2⟩
    · exact ended (by omega)

theorem fields_spans (s : Text) : (spans s s.length 0 none).length ≤ s.length ∧
    ∀ p ∈ spans s s.length 0 none, p.1 < p.2 ∧ p.2 ≤ s.length ∧ Clean s p.1 p.2 := by
  have := spans_facts s s.length 0 none (Nat.zero_le _) (by omega) (by simp)
  simpa using this

/-- There are at most as many parts as bytes. -/
theorem fields_size (s : Text) : (fields s).length ≤ s.length := by
  rw [fields, List.length_map]; exact (fields_spans s).1

/-- What is true for each part. -/
theorem fields_part (s x : Text) (h : x ∈ fields s) : 0 < x.length ∧ x.length ≤ s.length ∧ ∀ j, j < x.length → one (nth x j) = false := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  obtain ⟨h1, h2, h3⟩ := (fields_spans s).2 p hp
  have l : (slice s p).length = p.2 - p.1 := by rw [slice, List.length_drop, List.length_take]; omega
  refine ⟨by omega, by omega, fun j hj => ?_⟩
  rw [slice, nth_drop, nth_take _ _ _ (by omega)]
  exact h3 _ (by omega) (by omega)

/-- More characters than there are change nothing. -/
theorem spans_more (s : Text) (n m i : Nat) (st : Option Nat) (hn : s.length - i ≤ n) (hm : s.length - i ≤ m) : spans s n i st = spans s m i st := by
  induction n generalizing m i st with
  | zero => cases m with
    | zero => rfl
    | succ m => rw [spans, spans, if_neg (by omega)]
  | succ n ih => cases m with
    | zero => rw [spans, spans, if_neg (by omega)]
    | succ m =>
      rw [spans, spans]
      split
      · have size := decode_size (s.drop i) (by rw [List.length_drop]; omega)
        rw [ih m _ none (by omega) (by omega), ih m _ (some (st.getD i)) (by omega) (by omega)]
      · rfl

/-- The parts from the byte `i` on. -/
def rest (s : Text) (i : Nat) (st : Option Nat) : List (Nat × Nat) := spans s (s.length - i) i st
theorem rest_end (s : Text) (i : Nat) (st : Option Nat) (h : s.length ≤ i) : rest s i st = close st s.length := by
  rw [rest, show s.length - i = 0 by omega, spans]
theorem rest_step (s : Text) (i : Nat) (st : Option Nat) (h : i < s.length) : rest s i st =
    if space (decode (s.drop i)).1 then close st i ++ rest s (i + (decode (s.drop i)).2) none
    else rest s (i + (decode (s.drop i)).2) (some (st.getD i)) := by
  have size := decode_size (s.drop i) (by rw [List.length_drop]; omega)
  unfold rest
  rw [show s.length - i = (s.length - i - 1) + 1 by omega, spans, if_pos h]
  rw [spans_more s _ (s.length - (i + (decode (s.drop i)).2)) _ none (by omega) (by omega),
    spans_more s _ (s.length - (i + (decode (s.drop i)).2)) _ (some (st.getD i)) (by omega) (by omega)]
theorem rest_ascii (s : Text) (i : Nat) (st : Option Nat) (h : i < s.length) (small : nth s i < 128) : rest s i st =
    if one (nth s i) then close st i ++ rest s (i + 1) none else rest s (i + 1) (some (st.getD i)) := by
  rw [rest_step s i st h, decode_small (s.drop i) (by rw [List.length_drop]; omega) (by rw [nth_drop]; exact small)]
  simp only [nth_drop, Nat.add_zero, space_one _ small]

theorem wrap (x : Int) (h : -9223372036854775808 ≤ x ∧ x < 9223372036854775808) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]

/-- Fill the next element of a list that starts out empty. -/
theorem fill (a : List Text) (n : Nat) (x : Text) : (a ++ List.replicate (n + 1) []).set a.length x = (a ++ [x]) ++ List.replicate n [] := by
  rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.replicate_succ, List.set_cons_zero, List.append_assoc]; rfl

/-! ### unicode.IsSpace -/

section
variable {S : Type}
set_option linter.unusedVariables false in
/-- One pass of the search in Go's table of white space. -/
def goTable (next : Int → S) (done : Bool → S) (panic : S) (r_ : BitVec 16) (s0 : Int) : S :=
  (if (BitVec.ofInt 64 (1 + s0)).toInt < 5 then (if 0 ≤ (BitVec.ofInt 64 (1 + s0)).toInt ∧ (BitVec.ofInt 64 (1 + s0)).toInt < (([0, 0, 0, 0, 0] :
    List (BitVec 8)).length : Int) then (if r_ < ((fun key : Int => (if key = 0 then (160 : BitVec 16) else if key = 1 then (8192 : BitVec 16) else if
    key = 2 then (8232 : BitVec 16) else if key = 3 then (8239 : BitVec 16) else (12288 : BitVec 16) : BitVec 16)) (BitVec.ofInt 64 (1 + s0)).toInt)
    then (done false) else (if r_ ≤ ((fun key : Int => (if key = 0 then (5760 : BitVec 16) else if key = 1 then (8202 : BitVec 16) else if key = 2
    then (8233 : BitVec 16) else if key = 3 then (8287 : BitVec 16) else (12288 : BitVec 16) : BitVec 16)) (BitVec.ofInt 64 (1 + s0)).toInt) then (if
    ((fun key : Int => (if key = 0 then (5600 : BitVec 16) else if key = 1 then (1 : BitVec 16) else if key = 2 then (1 : BitVec 16) else if key = 3
    then (48 : BitVec 16) else (1 : BitVec 16) : BitVec 16)) (BitVec.ofInt 64 (1 + s0)).toInt) = (1 : BitVec 16) then (done true) else (if ((fun key :
    Int => (if key = 0 then (5600 : BitVec 16) else if key = 1 then (1 : BitVec 16) else if key = 2 then (1 : BitVec 16) else if key = 3 then (48 :
    BitVec 16) else (1 : BitVec 16) : BitVec 16)) (BitVec.ofInt 64 (1 + s0)).toInt) ≠ 0 then (done (decide (((r_ - ((fun key : Int => (if key = 0 then
    (160 : BitVec 16) else if key = 1 then (8192 : BitVec 16) else if key = 2 then (8232 : BitVec 16) else if key = 3 then (8239 : BitVec 16) else
    (12288 : BitVec 16) : BitVec 16)) (BitVec.ofInt 64 (1 + s0)).toInt)) % ((fun key : Int => (if key = 0 then (5600 : BitVec 16) else if key = 1 then
    (1 : BitVec 16) else if key = 2 then (1 : BitVec 16) else if key = 3 then (48 : BitVec 16) else (1 : BitVec 16) : BitVec 16)) (BitVec.ofInt 64 (1
    + s0)).toInt)) = (0 : BitVec 16)))) else panic)) else (next (BitVec.ofInt 64 (1 + s0)).toInt))) else panic) else (done false))

theorem table_run (next : Int → S) (done : Bool → S) (panic : S) (r : BitVec 16) (hr : 256 ≤ r.toNat) (run : Nat → Int → S)
    (goes : ∀ f a b, goTable next done panic r a = next b → run (f + 1) a = run f b)
    (ends : ∀ f a x, goTable next done panic r a = done x → run (f + 1) a = done x) (f : Nat) (hf : 6 ≤ f) : run f (-1) = done (space r.toNat) := by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 6 := ⟨f - 6, by omega⟩
  have lt := r.isLt
  have pass (k : Int) (lo hi st : BitVec 16) (h : ∀ a b : S, goTable next done panic r (k - 1) =
      if r < lo then done false else if r ≤ hi then (if st = 1 then done true else if st ≠ 0 then done (decide ((r - lo) % st = 0)) else panic) else next k)
      (g : Nat) (yes : lo.toNat ≤ r.toNat → r.toNat ≤ hi.toNat → st ≠ 0 ∧ (st = 1 → space r.toNat = true) ∧ (st ≠ 1 → decide ((r - lo) % st = 0) = space r.toNat))
      (no : r.toNat < lo.toNat → space r.toNat = false) (more : hi.toNat < r.toNat → run g k = done (space r.toNat)) :
      run (g + 1) (k - 1) = done (space r.toNat) := by
    have h := h panic panic
    simp only [BitVec.lt_def, BitVec.le_def] at h
    by_cases q : r.toNat < lo.toNat
    · rw [if_pos q] at h; rw [ends _ _ _ h, no q]
    rw [if_neg q] at h
    by_cases q' : r.toNat ≤ hi.toNat
    · obtain ⟨y1, y2, y3⟩ := yes (by omega) q'
      rw [if_pos q'] at h
      by_cases o : st = 1
      · rw [if_pos o] at h; rw [ends _ _ _ h, y2 o]
      · rw [if_neg o, if_pos y1] at h; rw [ends _ _ _ h, y3 o]
    · rw [if_neg q'] at h; rw [goes _ _ _ h]; exact more (by omega)
  have even (lo st : Nat) (l : BitVec 16) (d : BitVec 16) (hl : l.toNat = lo) (hd : d.toNat = st) (h : lo ≤ r.toNat) : ((r - l) % d = 0) = ((r.toNat - lo) % st = 0) := by
    rw [← BitVec.toNat_inj, BitVec.toNat_umod, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), hl, hd]; rfl
  have yes' (h : r.toNat = 5760 ∨ 8192 ≤ r.toNat ∧ r.toNat ≤ 8202 ∨ r.toNat = 8232 ∨ r.toNat = 8233 ∨ r.toNat = 8239 ∨ r.toNat = 8287 ∨ r.toNat = 12288) : space r.toNat = true := by
    simp only [space, decide_eq_true_eq]; omega
  have no' (h : ¬ (r.toNat = 5760 ∨ 8192 ≤ r.toNat ∧ r.toNat ≤ 8202 ∨ r.toNat = 8232 ∨ r.toNat = 8233 ∨ r.toNat = 8239 ∨ r.toNat = 8287 ∨ r.toNat = 12288)) : space r.toNat = false := by
    simp only [space, decide_eq_false_iff_not]; omega
  refine pass 0 160 5760 5600 (fun _ _ => rfl) _ (fun h1 h2 => ⟨by decide, fun e => absurd e (by decide), fun _ => ?_⟩) (fun h => ?_) fun h => ?_
  · change r.toNat ≤ 5760 at h2
    by_cases k : r.toNat = 5760
    · rw [yes' (by omega), decide_eq_true_eq, even 160 5600 _ _ rfl rfl h1, k]
    · rw [no' (by omega), decide_eq_false_iff_not, even 160 5600 _ _ rfl rfl h1]; omega
  · change r.toNat < 160 at h; omega
  change 5760 < r.toNat at h
  refine pass 1 8192 8202 1 (fun _ _ => rfl) _ (fun h1 h2 => ⟨by decide, fun _ => ?_, fun e => absurd rfl e⟩) (fun h => ?_) fun h => ?_
  · change 8192 ≤ r.toNat at h1; change r.toNat ≤ 8202 at h2; exact yes' (by omega)
  · change r.toNat < 8192 at h; exact no' (by omega)
  change 8202 < r.toNat at h
  refine pass 2 8232 8233 1 (fun _ _ => rfl) _ (fun h1 h2 => ⟨by decide, fun _ => ?_, fun e => absurd rfl e⟩) (fun h => ?_) fun h => ?_
  · change 8232 ≤ r.toNat at h1; change r.toNat ≤ 8233 at h2; exact yes' (by omega)
  · change r.toNat < 8232 at h; exact no' (by omega)
  change 8233 < r.toNat at h
  refine pass 3 8239 8287 48 (fun _ _ => rfl) _ (fun h1 h2 => ⟨by decide, fun e => absurd e (by decide), fun _ => ?_⟩) (fun h => ?_) fun h => ?_
  · change 8239 ≤ r.toNat at h1; change r.toNat ≤ 8287 at h2
    by_cases k : r.toNat = 8239 ∨ r.toNat = 8287
    · rw [yes' (by omega), decide_eq_true_eq, even 8239 48 _ _ rfl rfl h1]; omega
    · rw [no' (by omega), decide_eq_false_iff_not, even 8239 48 _ _ rfl rfl h1]; omega
  · change r.toNat < 8239 at h; exact no' (by omega)
  change 8287 < r.toNat at h
  refine pass 4 12288 12288 1 (fun _ _ => rfl) _ (fun h1 h2 => ⟨by decide, fun _ => ?_, fun e => absurd rfl e⟩) (fun h => ?_) fun h => ?_
  · change 12288 ≤ r.toNat at h1; change r.toNat ≤ 12288 at h2; exact yes' (by omega)
  · change r.toNat < 12288 at h; exact no' (by omega)
  change 12288 < r.toNat at h
  rw [ends _ _ false rfl, no' (by omega)]

/-- Go's check for white space outside Latin-1. -/
def goWide (done : Bool → S) (call : BitVec 16 → (Bool → S) → S) (r : Int) : S :=
  if (BitVec.ofInt 32 r) ≤ 12288 then call (BitVec.ofInt 16 r) (fun bound0 => done bound0) else done false

/-- The model of unicode.IsSpace. -/
def goSpace (done : Bool → S) (call : Int → (Bool → S) → S) (r : Int) : S :=
  (if (BitVec.ofInt 32 r) ≤ 255 then (if r = (9 : Int) then (done true) else (if r = (10 : Int) then (done true) else (if r = (11 : Int) then (done
    true) else (if r = (12 : Int) then (done true) else (if r = (13 : Int) then (done true) else (if r = (32 : Int) then (done true) else (if r =
    (133 : Int) then (done true) else (if r = (160 : Int) then (done true) else (done false))))))))) else (call r (fun bound0 => (done bound0))))

theorem word32 (v n : Nat) (h : v ≤ 1114111) (hn : n < 4294967296) : (BitVec.ofInt 32 (v : Int) ≤ BitVec.ofNat 32 n) ↔ v ≤ n := by
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega

theorem wide_eq (done : Bool → S) (call : BitVec 16 → (Bool → S) → S) (v : Nat) (h : v ≤ 1114111) (big : 256 ≤ v)
    (c : ∀ b : BitVec 16, 256 ≤ b.toNat → ∀ k, call b k = k (space b.toNat)) : goWide done call (v : Int) = done (space v) := by
  unfold goWide
  have e : ((BitVec.ofInt 32 (v : Int)) ≤ 12288) ↔ v ≤ 12288 := word32 v 12288 h (by omega)
  by_cases q : v ≤ 12288
  · have t : (BitVec.ofInt 16 (v : Int)).toNat = v := by rw [BitVec.toNat_ofInt]; omega
    rw [if_pos (e.2 q), c _ (by omega), t]
  · rw [if_neg (fun x => q (e.1 x))]
    congr 1; symm; simp only [space, decide_eq_false_iff_not]; omega

theorem space_eq (done : Bool → S) (call : Int → (Bool → S) → S) (v : Nat) (h : v ≤ 1114111)
    (c : 256 ≤ v → ∀ k, call v k = k (space v)) : goSpace done call (v : Int) = done (space v) := by
  unfold goSpace
  have e : ((BitVec.ofInt 32 (v : Int)) ≤ 255) ↔ v ≤ 255 := word32 v 255 h (by omega)
  by_cases q : v ≤ 255
  · rw [if_pos (e.2 q)]
    by_cases s : space v = true
    · simp only [s]; simp only [space, decide_eq_true_eq] at s
      repeat (refine of_ite (· = done true) (fun _ => rfl) (fun _ => ?_))
      omega
    · have s' : space v = false := by simpa using s
      rw [s']; simp only [space, decide_eq_false_iff_not] at s'
      repeat rw [if_neg (by omega)]
  · rw [if_neg (fun x => q (e.1 x)), c (by omega)]
end

/-! ### strings.FieldsFunc -/

section
variable {S P : Type} (next : Bool → List P → Int → Int → List Text → S) (done : List Text → S) (panic : S)
  (call : Int → (Bool → S) → S) (mk : Int → Int → P) (first last : P → Int)

/-- One pass of the two loops, as Vergo models them. -/
def goFunc (s_ : Text) (s0 : Bool) (s1 : List P) (s2 s3 : Int) (s4 : List Text) : S :=
  (if s0 then (if (BitVec.ofInt 64 (1 + s2)).toInt < s3 then (if 0 ≤ (BitVec.ofInt 64 (1 + s2)).toInt ∧ (BitVec.ofInt 64 (1 + s2)).toInt <
    (s1.length : Int) then (if 0 ≤ (first ((s1[(BitVec.ofInt 64 (1 + s2)).toInt.toNat]?).getD (mk 0 0))) ∧ (first ((s1[(BitVec.ofInt 64 (1 +
    s2)).toInt.toNat]?).getD (mk 0 0))) ≤ (last ((s1[(BitVec.ofInt 64 (1 + s2)).toInt.toNat]?).getD (mk 0 0))) ∧ (last ((s1[(BitVec.ofInt 64 (1 +
    s2)).toInt.toNat]?).getD (mk 0 0))) ≤ (s_.length : Int) then (if 0 ≤ (BitVec.ofInt 64 (1 + s2)).toInt ∧ (BitVec.ofInt 64 (1 + s2)).toInt <
    (s4.length : Int) then (if 0 ≤ (BitVec.ofInt 64 (1 + s2)).toInt ∧ (BitVec.ofInt 64 (1 + s2)).toInt < (s4.length : Int) then (next true s1
    (BitVec.ofInt 64 (1 + s2)).toInt s3 (s4.set (BitVec.ofInt 64 (1 + s2)).toInt.toNat ((s_.take (Int.toNat (last ((s1[(BitVec.ofInt 64 (1 +
    s2)).toInt.toNat]?).getD (mk 0 0))))).drop (Int.toNat (first ((s1[(BitVec.ofInt 64 (1 + s2)).toInt.toNat]?).getD (mk 0 0))))))) else panic) else
    panic) else panic) else panic) else (done s4)) else (if s3 < (s_.length : Int) then (call (runeAt s_ s3) (fun bound0 => (if bound0 then (if s2 ≥ 0
    then (next false (s1 ++ ([(mk s2 s3)] : List P)) (~~~(BitVec.ofInt 64 s2)).toInt (nextOffset s_ s3) ([] : List (List (BitVec 8)))) else (next
    false s1 s2 (nextOffset s_ s3) ([] : List (List (BitVec 8))))) else (if s2 < 0 then (next false s1 s3 (nextOffset s_ s3) ([] : List (List (BitVec
    8)))) else (next false s1 s2 (nextOffset s_ s3) ([] : List (List (BitVec 8)))))))) else (if s2 ≥ 0 then (if 0 ≤ ((s1 ++ ([(mk s2 (s_.length :
    Int))] : List P)).length : Int) ∧ ((s1 ++ ([(mk s2 (s_.length : Int))] : List P)).length : Int) ≤ (((s1 ++ ([(mk s2 (s_.length : Int))] : List
    P)).length : Int) : Int) then (next true (s1 ++ ([(mk s2 (s_.length : Int))] : List P)) (-1) ((s1 ++ ([(mk s2 (s_.length : Int))] : List
    P)).length : Int) (List.replicate (Int.toNat ((s1 ++ ([(mk s2 (s_.length : Int))] : List P)).length : Int)) [] : List (List (BitVec 8)))) else
    panic) else (if 0 ≤ (s1.length : Int) ∧ (s1.length : Int) ≤ ((s1.length : Int) : Int) then (next true s1 (-1) (s1.length : Int) (List.replicate
    (Int.toNat (s1.length : Int)) [] : List (List (BitVec 8)))) else panic))))

/-- The parts as Go keeps them. -/
def kept (ps : List (Nat × Nat)) : List P := ps.map fun p => mk p.1 p.2

variable {s : Text} {run : Nat → Bool → List P → Int → Int → List Text → S} (size : (s.length : Int) ≤ 9223372036854775807)
  (hf : ∀ a b, first (mk a b) = a) (hl : ∀ a b, last (mk a b) = b)
  (goes : ∀ f s0 s1 s2 s3 s4 t0 t1 t2 t3 t4, goFunc next done panic call mk first last s s0 s1 s2 s3 s4 = next t0 t1 t2 t3 t4 →
    run (f + 1) s0 s1 s2 s3 s4 = run f t0 t1 t2 t3 t4)
  (ends : ∀ f s0 s1 s2 s3 s4 r, goFunc next done panic call mk first last s s0 s1 s2 s3 s4 = done r → run (f + 1) s0 s1 s2 s3 s4 = done r)

include size hf hl goes ends in
/-- The loop that cuts out the parts. -/
theorem cut_run (ps : List (Nat × Nat)) (ok : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 ≤ s.length) (few : ps.length ≤ s.length) (k i : Nat) (h : i + k = ps.length)
    (f : Nat) (hk : k < f) : run f true (kept mk ps) ((i : Int) - 1) ps.length ((ps.take i).map (slice s) ++ List.replicate k []) = done (ps.map (slice s)) := by
  have w : (BitVec.ofInt 64 (1 + ((i : Int) - 1))).toInt = (i : Int) := by rw [wrap _ (by omega)]; omega
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  induction k generalizing i f with
  | zero =>
    refine ends _ _ _ _ _ _ _ ?_
    rw [goFunc, if_pos rfl, w, if_neg (by omega), List.take_of_length_le (by omega)]; simp
  | succ k ih =>
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have hi : i < ps.length := by omega
    have o := ok _ (List.getElem_mem hi)
    have len : ((ps.take i).map (slice s)).length = i := by rw [List.length_map, List.length_take]; omega
    have at_ : ((kept mk ps)[i]?).getD (mk 0 0) = mk (ps[i].1 : Int) (ps[i].2 : Int) := by
      rw [kept, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
    have next' := ih (i + 1) (by omega) (by rw [wrap _ (by omega)]; omega) f (by omega)
    rw [show ((i + 1 : Nat) : Int) - 1 = i by omega] at next'
    rw [← next']
    refine goes _ _ _ _ _ _ _ _ _ _ _ ?_
    have l1 : (((ps.take i).map (slice s) ++ List.replicate (k + 1) []).length : Int) = ps.length := by
      rw [List.length_append, len, List.length_replicate]; omega
    have l2 : ((kept mk ps).length : Int) = ps.length := by rw [kept, List.length_map]
    rw [goFunc, if_pos rfl, w, if_pos (by omega), l2, l1, if_pos (by omega), Int.toNat_natCast, at_, hf, hl, if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    congr 1
    have := fill ((ps.take i).map (slice s)) k (slice s ps[i])
    rw [len] at this
    rw [Int.toNat_natCast, Int.toNat_natCast]
    refine Eq.trans this ?_
    rw [show (ps.take (i + 1)) = ps.take i ++ [ps[i]] by rw [List.take_succ, List.getElem?_eq_getElem hi]; rfl, List.map_append]; rfl

/-- How Go keeps the start of a part. -/
def Start (st : Option Nat) (x : Int) : Prop := match st with | some b => x = b | none => -9223372036854775808 ≤ x ∧ x < 0

theorem flipped (b : Int) (h : 0 ≤ b ∧ b < 9223372036854775808) : (~~~(BitVec.ofInt 64 b)).toInt = -b - 1 := by
  rw [BitVec.toInt_not, BitVec.toNat_ofInt, Int.bmod_def]; omega

variable (hc : ∀ v : Nat, v ≤ 1114111 → ∀ k, call v k = k (space v))
include size hf hl goes ends hc

/-- The loop that looks for the parts. -/
theorem find_run (n i : Nat) (hn : s.length - i ≤ n) (hi : i ≤ s.length) (st : Option Nat) (x : Int) (hx : Start st x) (hb : ∀ b, st = some b → b < i)
    (ps : List (Nat × Nat)) (whole : ps ++ rest s i st = rest s 0 none) (f : Nat) (hk : n + s.length + 2 ≤ f) :
    run f false (kept mk ps) x i [] = done (fields s) := by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have all := fields_spans s
  have eq : fields s = (rest s 0 none).map (slice s) := rfl
  have eq' : spans s s.length 0 none = rest s 0 none := rfl
  rw [eq'] at all
  have cut := cut_run next done panic call mk first last size hf hl goes ends (rest s 0 none) (fun p hp => ⟨(all.2 p hp).1, (all.2 p hp).2.1⟩) all.1 (rest s 0 none).length 0
    (by omega) f (by omega)
  rw [← eq] at cut
  have finish (e : i = s.length) : run (f + 1) false (kept mk ps) x i [] = done (fields s) := by
    rw [← cut]
    refine goes _ _ _ _ _ _ _ _ _ _ _ ?_
    rw [rest_end s i st (by omega)] at whole
    rw [goFunc, if_neg (by simp), if_neg (by omega)]
    cases st with
    | none =>
      rw [close, List.append_nil] at whole
      have hx : x < 0 := hx.2
      rw [if_neg (by omega), if_pos (by omega), ← whole]
      simp [kept]
    | some b =>
      have hx : x = b := hx
      rw [close] at whole
      have k : kept mk ps ++ [mk x (s.length : Int)] = kept mk (rest s 0 none) := by rw [← whole, hx]; simp [kept]
      rw [if_pos (by omega), k, if_pos (by omega)]
      simp [kept]
  induction n generalizing i st x ps f with
  | zero => exact finish (by omega)
  | succ n ih =>
    by_cases lt : i < s.length
    · have size' := decode_size (s.drop i) (by rw [List.length_drop]; omega)
      rw [List.length_drop] at size'
      have r : runeAt s (i : Int) = ((decode (s.drop i)).1 : Int) := by rw [runeAt, if_neg (by omega), Int.toNat_natCast]
      have o : nextOffset s (i : Int) = ((i + (decode (s.drop i)).2 : Nat) : Int) := by rw [nextOffset, if_neg (by omega), Int.toNat_natCast]; omega
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      have cut' := cut_run next done panic call mk first last size hf hl goes ends (rest s 0 none) (fun p hp => ⟨(all.2 p hp).1, (all.2 p hp).2.1⟩) all.1 (rest s 0 none).length 0
        (by omega) f (by omega)
      rw [← eq] at cut'
      have step (st' : Option Nat) (x' : Int) (ps' : List (Nat × Nat)) (h1 : Start st' x') (h2 : ∀ b, st' = some b → b < i + (decode (s.drop i)).2)
          (h3 : ps' ++ rest s (i + (decode (s.drop i)).2) st' = rest s 0 none)
          (h4 : goFunc next done panic call mk first last s false (kept mk ps) x i [] = next false (kept mk ps') x' ((i + (decode (s.drop i)).2 : Nat) : Int) []) :
          run (f + 1 + 1) false (kept mk ps) x i [] = done (fields s) := by
        rw [goes _ _ _ _ _ _ _ _ _ _ _ h4]
        refine ih _ (by omega) (by omega) st' x' h1 h2 ps' h3 f (by omega) cut' ?_
        intro e
        rw [← cut']
        refine goes _ _ _ _ _ _ _ _ _ _ _ ?_
        rw [rest_end s _ st' (by omega)] at h3
        rw [goFunc, if_neg (by simp), if_neg (by omega)]
        cases st' with
        | none =>
          rw [close, List.append_nil] at h3
          have h1 : x' < 0 := h1.2
          rw [if_neg (by omega), if_pos (by omega), ← h3]
          simp [kept]
        | some b =>
          have h1 : x' = b := h1
          rw [close] at h3
          have k : kept mk ps' ++ [mk x' (s.length : Int)] = kept mk (rest s 0 none) := by rw [← h3, h1]; simp [kept]
          rw [if_pos (by omega), k, if_pos (by omega)]
          simp [kept]
      rw [rest_step s i st lt] at whole
      by_cases sp : space (decode (s.drop i)).1 = true
      · rw [if_pos sp] at whole
        cases st with
        | none =>
          have hx' : x < 0 := hx.2
          refine step none x ps hx (by simp) (by simpa [close] using whole) ?_
          rw [goFunc, if_neg (by simp), if_pos (by omega), r, hc _ size'.2.2.2, if_pos sp, if_neg (by omega), o]
        | some b =>
          have hx' : x = b := hx
          have := hb b rfl
          refine step none (-x - 1) (ps ++ [(b, i)]) ⟨by omega, by omega⟩ (by simp) (by simpa [close] using whole) ?_
          rw [goFunc, if_neg (by simp), if_pos (by omega), r, hc _ size'.2.2.2, if_pos sp, if_pos (by omega), o, flipped x (by omega), hx']
          simp [kept]
      · rw [if_neg sp] at whole
        cases st with
        | none =>
          have hx' : x < 0 := hx.2
          refine step (some i) i ps rfl (by simp; omega) whole ?_
          rw [goFunc, if_neg (by simp), if_pos (by omega), r, hc _ size'.2.2.2, if_neg sp, if_pos (by omega), o]
        | some b =>
          have hx' : x = b := hx
          have := hb b rfl
          refine step (some b) x ps hx (by simp; omega) whole ?_
          rw [goFunc, if_neg (by simp), if_pos (by omega), r, hc _ size'.2.2.2, if_neg sp, if_neg (by omega), o]
    · exact finish (by omega)

theorem func_run (f : Nat) (hk : 2 * s.length + 2 ≤ f) : run f false [] (-1) 0 [] = done (fields s) :=
  find_run next done panic call mk first last size hf hl goes ends hc s.length 0 (by omega) (by omega) none (-1) ⟨by omega, by omega⟩ (by simp) [] rfl f (by omega)
end

/-! ### strings.Fields -/

def whites : List Nat := (List.range 256).map fun a => if one a then 1 else 0

section
variable {S : Type} (next : Bool → Bool → Int → Int → BitVec 8 → Int → List Text → S) (done : List Text → S) (panic : S) (call : (List Text → S) → S)

/-- One pass of the loops, as Vergo models them. -/
def goFields (t : List Nat) (s_ : Text) (s0 s1 : Bool) (s2 s3 : Int) (s4 : BitVec 8) (s5 : Int) (s6 : List Text) : S :=
  (if s0 then (if s1 then (if s2 < (s_.length : Int) then (if 0 ≤ s2 ∧ s2 < (s_.length : Int) then (if (BitVec.ofNat 8 ((t[((s_[s2.toNat]?).getD
    0).toNat]?).getD 0)) ≠ 0 then (next true true (BitVec.ofInt 64 (1 + s2)).toInt s3 0 0 s6) else (next true false s3 s2 0 s2 s6)) else panic) else
    (next true false s3 s2 0 s2 s6)) else (if s5 < (s_.length : Int) then (if 0 ≤ s5 ∧ s5 < (s_.length : Int) then (if (BitVec.ofNat 8
    ((t[((s_[s5.toNat]?).getD 0).toNat]?).getD 0)) = 0 then (next true false s2 s3 0 (BitVec.ofInt 64 (1 + s5)).toInt s6) else (if 0 ≤ s3 ∧ s3 ≤ s5 ∧
    s5 ≤ (s_.length : Int) then (if 0 ≤ s2 ∧ s2 < (s6.length : Int) then (if 0 ≤ s2 ∧ s2 < (s6.length : Int) then (next true true (BitVec.ofInt 64 (1
    + s5)).toInt (BitVec.ofInt 64 (1 + s2)).toInt 0 0 (s6.set s2.toNat ((s_.take (Int.toNat s5)).drop (Int.toNat s3)))) else panic) else panic) else
    panic)) else panic) else (if s3 < (s_.length : Int) then (if 0 ≤ s3 ∧ s3 ≤ (s_.length : Int) ∧ (s_.length : Int) ≤ (s_.length : Int) then (if 0 ≤
    s2 ∧ s2 < (s6.length : Int) then (if 0 ≤ s2 ∧ s2 < (s6.length : Int) then (done (s6.set s2.toNat ((s_.take (Int.toNat (s_.length : Int))).drop
    (Int.toNat s3)))) else panic) else panic) else panic) else (done s6)))) else (if s1 then (if s2 < (s_.length : Int) then (if 0 ≤ s2 ∧ s2 <
    (s_.length : Int) then (if (BitVec.ofNat 8 ((t[((s_[s2.toNat]?).getD 0).toNat]?).getD 0)) ≠ 0 then (next false true (BitVec.ofInt 64 (1 +
    s2)).toInt 0 0 0 s6) else (next true false 0 s2 0 s2 s6)) else panic) else (next true false 0 s2 0 s2 s6)) else (if s5 < (s_.length : Int) then
    (if 0 ≤ s5 ∧ s5 < (s_.length : Int) then (next false false (BitVec.ofInt 64 (s2 + ((BitVec.ofInt 64 s3) &&& (BitVec.ofInt 64 (~~~(BitVec.ofInt 64
    (BitVec.ofNat 64 (BitVec.ofNat 8 ((t[((s_[s5.toNat]?).getD 0).toNat]?).getD 0)).toNat).toInt)).toInt)).toInt)).toInt (BitVec.ofNat 64
    (BitVec.ofNat 8 ((t[((s_[s5.toNat]?).getD 0).toNat]?).getD 0)).toNat).toInt (s4 ||| ((s_[s5.toNat]?).getD 0)) (BitVec.ofInt 64 (1 + s5)).toInt ([]
    : List (List (BitVec 8)))) else panic) else (if s4 ≥ 128 then (call (fun bound0 => (done bound0))) else (if 0 ≤ s2 ∧ s2 ≤ (s2 : Int) then (next
    false true 0 0 0 0 (List.replicate (Int.toNat s2) [] : List (List (BitVec 8)))) else panic)))))

/-- What Go's table says about a byte. -/
def mark (a : BitVec 8) : BitVec 8 := if one a.toNat then 1 else 0
theorem marked (a : BitVec 8) : BitVec.ofNat 8 ((whites[a.toNat]?).getD 0) = mark a := by
  unfold whites; rw [RuleRune.tabled]; unfold mark; split <;> rfl

theorem counted (b : Bool) (n : Int) (a : BitVec 8) (h : 0 ≤ n ∧ n < 9223372036854775807) :
    (BitVec.ofInt 64 (n + ((BitVec.ofInt 64 (if b then 1 else 0)) &&& (BitVec.ofInt 64 (~~~(BitVec.ofInt 64 (BitVec.ofNat 64 (mark a).toNat).toInt)).toInt)).toInt)).toInt =
      n + (if b ∧ one a.toNat = false then 1 else 0) := by
  have e : ((BitVec.ofInt 64 (if b then 1 else 0)) &&& (BitVec.ofInt 64 (~~~(BitVec.ofInt 64 (BitVec.ofNat 64 (mark a).toNat).toInt)).toInt)).toInt =
      (if b ∧ one a.toNat = false then 1 else 0) := by
    unfold mark; cases b <;> cases one a.toNat <;> decide
  rw [e]; split <;> rw [wrap _ (by omega)]
theorem flag (a : BitVec 8) : (BitVec.ofNat 64 (mark a).toNat).toInt = if one a.toNat then 1 else 0 := by unfold mark; cases one a.toNat <;> decide

variable {s : Text} {run : Nat → Bool → Bool → Int → Int → BitVec 8 → Int → List Text → S} (size : (s.length : Int) ≤ 9223372036854775807)
  (goes : ∀ f s0 s1 s2 s3 s4 s5 s6 t0 t1 t2 t3 t4 t5 t6, goFields next done panic call whites s s0 s1 s2 s3 s4 s5 s6 = next t0 t1 t2 t3 t4 t5 t6 →
    run (f + 1) s0 s1 s2 s3 s4 s5 s6 = run f t0 t1 t2 t3 t4 t5 t6)
  (ends : ∀ f s0 s1 s2 s3 s4 s5 s6 r, goFields next done panic call whites s s0 s1 s2 s3 s4 s5 s6 = done r → run (f + 1) s0 s1 s2 s3 s4 s5 s6 = done r)

theorem or_small (a b : BitVec 8) (h : ¬ (a ||| b) ≥ 128) : ¬ a ≥ 128 ∧ b.toNat < 128 := by
  simp only [ge_iff_le, BitVec.le_def, BitVec.toNat_or, Nat.not_le] at h ⊢
  have := @Nat.left_le_or a.toNat b.toNat
  have := @Nat.right_le_or a.toNat b.toNat
  exact ⟨by omega, by change _ < 128 at h; omega⟩

include size goes in
/-- The loop that counts the parts of an ASCII string. -/
theorem count_run (k i : Nat) (h : i + k = s.length) (n : Nat) (hn : n ≤ i) (st : Option Nat) (bits : BitVec 8) :
    ∃ m b bits', (∀ f, run (f + k) false false n (if st = none then 1 else 0) bits i [] = run f false false (m : Nat) b bits' s.length []) ∧
      (¬ bits' ≥ 128 → ¬ bits ≥ 128 ∧ (∀ j, i ≤ j → j < s.length → nth s j < 128) ∧ m + (if st = none then 0 else 1) = n + (rest s i st).length) := by
  induction k generalizing i n st bits with
  | zero =>
    refine ⟨n, _, bits, fun f => by rw [show s.length = i by omega]; rfl, fun small => ⟨small, fun j _ _ => by omega, ?_⟩⟩
    rw [rest_end s i st (by omega)]; cases st <;> rfl
  | succ k ih =>
    have hi : i < s.length := by omega
    let a := (s[i]?).getD 0
    have hw : (if st = none then (1 : Int) else 0) = (if (decide (st = none)) = true then 1 else 0) := by cases st <;> rfl
    obtain ⟨m, b, bits', r, facts⟩ := ih (i + 1) (by omega) (n + if (decide (st = none)) = true ∧ one a.toNat = false then 1 else 0) (by split <;> omega)
      (if one a.toNat then none else some (st.getD i)) (bits ||| a)
    refine ⟨m, b, bits', fun f => ?_, fun small => ?_⟩
    · rw [← r f, ← Nat.add_assoc]
      refine goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
      rw [goFields, if_neg (by simp), if_neg (by simp), if_pos (by omega), if_pos (by omega), Int.toNat_natCast, marked, hw, counted _ _ _ (by omega), flag, wrap (1 + (i : Int)) (by omega)]
      congr 1
      · split <;> simp
      · cases one a.toNat <;> rfl
      · omega
    · obtain ⟨h1, h2, h3⟩ := facts small
      obtain ⟨h4, h5⟩ := or_small _ _ h1
      refine ⟨h4, fun j h6 h7 => ?_, ?_⟩
      · by_cases e : j = i
        · subst e; exact h5
        · exact h2 j (by omega) h7
      · rw [rest_ascii s i st hi h5]
        have an : nth s i = a.toNat := rfl
        rw [an]
        cases o : one a.toNat <;> cases st <;> simp [o, close] at h3 ⊢ <;> omega

/-- The start of the part that Go is in, if it is in one. -/
def inside (b i : Nat) : Option Nat := if b < i then some b else none

variable (small : ∀ j, j < s.length → nth s j < 128)
include size goes ends small

/-- The loops that cut out the parts. Between two parts, Go looks for the next one. -/
theorem parts_run (m i b : Nat) (hi : i ≤ s.length) (hm : s.length - i ≤ m) (all : List Text) (few : all.length ≤ i) (f : Nat) (hf : 2 * m + 2 ≤ f) :
    (b ≤ i → (b = i → i < s.length → one (nth s i) = false) →
      run f true false all.length b 0 i (all ++ List.replicate (rest s i (inside b i)).length []) = done (all ++ (rest s i (inside b i)).map (slice s))) ∧
    run (f + 1) true true i all.length 0 0 (all ++ List.replicate (rest s i none).length []) = done (all ++ (rest s i none).map (slice s)) := by
  induction m generalizing i b all f with
  | zero =>
    have e : i = s.length := by omega
    subst e
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have stop (b : Nat) (all : List Text) (f : Nat) (hb : b ≤ s.length) : run (f + 1) true false all.length b 0 s.length
        (all ++ List.replicate (rest s s.length (inside b s.length)).length []) = done (all ++ (rest s s.length (inside b s.length)).map (slice s)) := by
      refine ends _ _ _ _ _ _ _ _ _ ?_
      rw [goFields, if_pos rfl, if_neg (by simp), if_neg (by omega), rest_end _ _ _ (Nat.le_refl _), inside]
      by_cases q : b < s.length
      · have l : ((all ++ List.replicate (close (some b) s.length).length []).length : Int) = all.length + 1 := by simp [close]
        rw [if_pos (by omega), if_pos q, if_pos (by omega), l, if_pos (by omega), if_pos (by omega), Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast]
        congr 1
        exact fill all 0 _ |>.trans (by simp [close, slice])
      · rw [if_neg (by omega), if_neg q]; simp [close]
    refine ⟨fun hb _ => stop b all f hb, ?_⟩
    have := stop s.length all f (Nat.le_refl _)
    rw [show inside s.length s.length = none from if_neg (Nat.lt_irrefl _)] at this
    rw [← this]
    refine goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
    rw [goFields, if_pos rfl, if_pos rfl, if_neg (by omega)]
  | succ m ih =>
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
    have cut (b : Nat) (f : Nat) (hf : 2 * m + 2 ≤ f) (hb : b ≤ i) (new : b = i → i < s.length → one (nth s i) = false) :
        run (f + 2) true false all.length b 0 i (all ++ List.replicate (rest s i (inside b i)).length []) = done (all ++ (rest s i (inside b i)).map (slice s)) := by
      by_cases lt : i < s.length
      · have r := rest_ascii s i (inside b i) lt (small i lt)
        have at_ : (s[(i : Int).toNat]?).getD 0 = (s[i]?).getD 0 := by rw [Int.toNat_natCast]
        have w : (BitVec.ofInt 64 (1 + (i : Int))).toInt = ((i + 1 : Nat) : Int) := by rw [wrap _ (by omega)]; omega
        cases o : one (nth s i) with
        | false =>
          rw [o, if_neg (by simp)] at r
          have st : some ((inside b i).getD i) = inside b (i + 1) := by
            unfold inside; rw [if_pos (show b < i + 1 by omega)]; split
            · rfl
            · simp; omega
          rw [st] at r
          rw [r, ← (ih (i + 1) b (by omega) (by omega) all (by omega) (f + 1) (by omega)).1 (by omega) (by omega)]
          refine goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
          rw [goFields, if_pos rfl, if_neg (by simp), if_pos (by omega), if_pos (by omega), at_, marked, if_pos (by unfold mark; rw [show one ((s[i]?).getD 0).toNat = false from o]; rfl), w]
        | true =>
          have hb' : b < i := by
            rcases Nat.lt_or_ge b i with h | h
            · exact h
            · rw [new (by omega) lt] at o; cases o
          rw [o, if_pos rfl, show inside b i = some b from if_pos hb', close] at r
          rw [show inside b i = some b from if_pos hb', r]
          have l : ((all ++ List.replicate ([(b, i)] ++ rest s (i + 1) none).length []).length : Int) = all.length + 1 + (rest s (i + 1) none).length := by simp; omega
          have := (ih (i + 1) b (by omega) (by omega) (all ++ [slice s (b, i)]) (by simp; omega) f (by omega)).2
          rw [List.map_append, ← List.append_assoc, show ([(b, i)] : List (Nat × Nat)).map (slice s) = [slice s (b, i)] from rfl, ← this]
          refine goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
          rw [goFields, if_pos rfl, if_neg (by simp), if_pos (by omega), if_pos (by omega), at_, marked,
            if_neg (by unfold mark; rw [show one ((s[i]?).getD 0).toNat = true from o]; decide), if_pos (by omega), l, if_pos (by omega), if_pos (by omega), w,
            wrap (1 + (all.length : Int)) (by omega), Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast]
          congr 1
          · simp; omega
          · rw [List.length_append, List.length_singleton, Nat.add_comm 1]; exact fill all _ _
      · have e : i = s.length := by omega
        subst e
        exact (ih s.length b (Nat.le_refl _) (by omega) all few (f + 2) (by omega)).1 hb new
    refine ⟨cut b f (by omega), ?_⟩
    by_cases lt : i < s.length
    · have r := rest_ascii s i none lt (small i lt)
      have at_ : (s[(i : Int).toNat]?).getD 0 = (s[i]?).getD 0 := by rw [Int.toNat_natCast]
      have w : (BitVec.ofInt 64 (1 + (i : Int))).toInt = ((i + 1 : Nat) : Int) := by rw [wrap _ (by omega)]; omega
      cases o : one (nth s i) with
      | false =>
        have := cut i f (by omega) (Nat.le_refl _) (fun _ _ => o)
        rw [show inside i i = none from if_neg (Nat.lt_irrefl _)] at this
        rw [← this]
        refine goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
        rw [goFields, if_pos rfl, if_pos rfl, if_pos (by omega), if_pos (by omega), at_, marked, if_neg (by unfold mark; rw [show one ((s[i]?).getD 0).toNat = false from o]; decide)]
      | true =>
        rw [o, if_pos rfl, close, List.nil_append] at r
        rw [r, ← (ih (i + 1) b (by omega) (by omega) all (by omega) (f + 1) (by omega)).2]
        refine goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
        rw [goFields, if_pos rfl, if_pos rfl, if_pos (by omega), if_pos (by omega), at_, marked, if_pos (by unfold mark; rw [show one ((s[i]?).getD 0).toNat = true from o]; decide), w]
    · have e : i = s.length := by omega
      subst e
      exact (ih s.length b (Nat.le_refl _) (by omega) all few (f + 2) (by omega)).2

/-- The loop that looks for the first part. -/
theorem skip_run (k i : Nat) (h : i + k = s.length) (n : Nat) (hn : n = (rest s i none).length) (f : Nat) (hf : 3 * k + 4 ≤ f) :
    run f false true i 0 0 0 (List.replicate n []) = done ((rest s i none).map (slice s)) := by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  subst hn
  have start (new : i < s.length → one (nth s i) = false) : run f true false 0 i 0 i (List.replicate (rest s i none).length []) = done ((rest s i none).map (slice s)) := by
    have := (parts_run next done panic call size goes ends small (s.length - i) i i (by omega) (Nat.le_refl _) [] (Nat.zero_le _) f (by omega)).1 (Nat.le_refl _) (fun _ => new)
    rw [show inside i i = none from if_neg (Nat.lt_irrefl _)] at this
    exact this
  induction k generalizing i f with
  | zero =>
    rw [← start (by omega)]
    refine goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
    rw [goFields, if_neg (by simp), if_pos rfl, if_neg (by omega)]
  | succ k ih =>
    have at_ : (s[(i : Int).toNat]?).getD 0 = (s[i]?).getD 0 := by rw [Int.toNat_natCast]
    have w : (BitVec.ofInt 64 (1 + (i : Int))).toInt = ((i + 1 : Nat) : Int) := by rw [wrap _ (by omega)]; omega
    cases o : one (nth s i) with
    | false =>
      rw [← start (fun _ => o)]
      refine goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
      rw [goFields, if_neg (by simp), if_pos rfl, if_pos (by omega), if_pos (by omega), at_, marked, if_neg (by unfold mark; rw [show one ((s[i]?).getD 0).toNat = false from o]; decide)]
    | true =>
      have r := rest_ascii s i none (by omega) (small i (by omega))
      rw [o, if_pos rfl, close, List.nil_append] at r
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      rw [r, ← ih (i + 1) (by omega) f (by omega) (fun new => by
        have := (parts_run next done panic call size goes ends small (s.length - (i + 1)) (i + 1) (i + 1) (by omega) (Nat.le_refl _) [] (Nat.zero_le _) f (by omega)).1 (Nat.le_refl _) (fun _ => new)
        rw [show inside (i + 1) (i + 1) = none from if_neg (Nat.lt_irrefl _)] at this
        exact this)]
      refine goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
      rw [goFields, if_neg (by simp), if_pos rfl, if_pos (by omega), if_pos (by omega), at_, marked, if_pos (by unfold mark; rw [show one ((s[i]?).getD 0).toNat = true from o]; decide), w]

omit small in
/-- Go's strings.Fields returns `fields`. -/
theorem fields_run (hc : ∀ k, call k = k (fields s)) (f : Nat) (hf : 4 * s.length + 10 ≤ f) : run f false false 0 1 0 0 [] = done (fields s) := by
  obtain ⟨m, b, bits, r, facts⟩ := count_run next done panic call size goes s.length 0 (by omega) 0 (Nat.le_refl _) none 0
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 + s.length := ⟨f - 1 - s.length, by omega⟩
  refine (r (f + 1)).trans ?_
  by_cases big : bits ≥ 128
  · refine ends _ _ _ _ _ _ _ _ _ ?_
    rw [goFields, if_neg (by simp), if_neg (by simp), if_neg (by omega), if_pos big, hc]
  · obtain ⟨_, small, same⟩ := facts big
    have := skip_run next done panic call size goes ends (fun j h => small j (Nat.zero_le _) h) s.length 0 (by omega) m (by simpa using same) f (by omega)
    refine Eq.trans ?_ this
    refine goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
    rw [goFields, if_neg (by simp), if_neg (by simp), if_neg (by omega), if_neg big, if_pos (by omega)]; rfl
end

/-! ### Rules about the result -/

/-- Linear arithmetic knows lengths but not lists. -/
theorem field_empty (s : Text) (i : Nat) : ((fields s)[i]?.getD [] = []) = (((fields s)[i]?.getD []).length = 0) := by simp

theorem field_length (s : Text) (i : Nat) : ((fields s)[i]?.getD []).length ≤ s.length ∧ (i < (fields s).length → 0 < ((fields s)[i]?.getD []).length) := by
  by_cases h : i < (fields s).length
  · rw [List.getElem?_eq_getElem h, Option.getD_some]
    have := fields_part s _ (List.getElem_mem h)
    exact ⟨this.2.1, fun _ => this.1⟩
  · rw [List.getElem?_eq_none (by omega)]; exact ⟨Nat.zero_le _, fun k => absurd k h⟩

/-- A part has no ASCII white space. -/
theorem field_byte (s : Text) (i j : Nat) : let b := ((((fields s)[i]?.getD [])[j]?).getD 0).toNat; (b < 9 ∨ 13 < b) ∧ b ≠ 32 := by
  suffices one (nth ((fields s)[i]?.getD []) j) = false by simp only [one, decide_eq_false_iff_not] at this; unfold nth at this; dsimp only; omega
  by_cases h : i < (fields s).length
  · rw [List.getElem?_eq_getElem h, Option.getD_some]
    have := (fields_part s _ (List.getElem_mem h)).2.2 j
    by_cases k : j < ((fields s)[i]).length
    · exact this k
    · rw [nth_past _ _ (by omega)]; rfl
  · rw [List.getElem?_eq_none (by omega), nth_past _ _ (Nat.zero_le _)]; rfl

theorem field_clean (s : Text) (c : BitVec 8) (h : one c.toNat = true) (i : Nat) : c ∉ (fields s)[i]?.getD [] := by
  intro m
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp m
  have := field_byte s i j
  rw [List.getElem?_eq_getElem hj, Option.getD_some, e] at this
  simp only [one, decide_eq_true_eq] at h; dsimp only at this; omega
theorem field_search (s : Text) (c : BitVec 8) (h : one c.toNat = true) (i : Nat) : RuleSplit.index ((fields s)[i]?.getD []) c = -1 :=
  RuleSplit.index_none _ _ (field_clean s c h i)

/-- Add what is known about each result. -/
elab "fields_facts" : tactic => do
  evalTactic (← `(tactic| try simp only [field_empty, RuleSplit.index_self] at *))
  let all ← allTerms
  let mut found := false
  for e in all do
    if e.hasLooseBVars then continue
    if let (``fields, #[s]) := e.getAppFnArgs then
      found := true
      learn (return mkApp (mkConst ``fields_size) s)
    -- The part that `x` stands for, if it is one.
    let part? (x : Expr) : Option (Expr × Expr) := do
      let (``Option.getD, #[_, get, _]) := x.getAppFnArgs | none
      let (``GetElem?.getElem?, #[_, _, _, _, _, l, i]) := get.getAppFnArgs | none
      let (``fields, #[s]) := l.getAppFnArgs | none
      return (s, i)
    if let some (s, i) := part? e then learn (return mkApp2 (mkConst ``field_length) s i)
    if let (``Option.getD, #[_, get, _]) := e.getAppFnArgs then
      if let (``GetElem?.getElem?, #[_, _, _, _, _, l, j]) := get.getAppFnArgs then
        if let some (s, i) := part? l then learn do
          let proof := mkApp3 (mkConst ``field_byte) s i j
          mkExpectedTypeHint proof (← Core.betaReduce (← zetaReduce (← inferType proof)))
    let search? : Option (Expr × Expr) := do
      if e.isAppOfArity ``RuleSplit.index 2 then return (e.appFn!.appArg!, e.appArg!)
      if e.isAppOfArity ``Membership.mem 5 then return (e.getArg! 3, e.getArg! 4)
      none
    if let some (x, c) := search? then
      if let some (s, i) := part? x then
        if let some ⟨_, b⟩ ← withMainContext do getBitVecValue? c then
          if one b.toNat then
            let white ← withMainContext do mkDecideProof (← mkEq (mkApp (mkConst ``one) (← mkAppM ``BitVec.toNat #[c])) (mkConst ``Bool.true))
            learn (return mkApp4 (mkConst (if e.isAppOf ``Membership.mem then ``field_clean else ``field_search)) s c white i)
  unless found do throwError "no result"

/-- Go accepts every string. -/
macro "fields_fits" : tactic => `(tactic| fail "nothing to show")

/-- Prove a goal about the parts. -/
macro "fields_rule" : tactic => `(tactic| (fields_facts; first | assumption | omega | (simp_all; done) | (simp_all; omega)))

/-! ### Finding the function in a generated model -/

/-- Commands that show that the function `n` in a model is strings.Fields. -/
def links (n : Name) : Command.CommandElabM (Array Syntax) := do
  let func := callee n 0
  let isSpace := callee func 0
  let wide := callee isSpace 0
  let table := callee wide 0
  let #[impl, run, step, next, done, panic, out, ran, bytes, written] := idents n
    #["implementation", "run", "step", "Step.next", "Step.done", "Step.panic", "Step.exhausted", "ran0", "byteTable0", "written"] | return #[]
  let #[fImpl, fRun, fStep, fNext, fDone, fPanic, fOut, fRan, cuts] := idents func
    #["implementation", "run", "step", "Step.next", "Step.done", "Step.panic", "Step.exhausted", "ran0", "cuts"] | return #[]
  let #[sImpl, sDone, sPanic, sOut, sRan, spaces] := idents isSpace #["implementation", "Step.done", "Step.panic", "Step.exhausted", "ran0", "spaces"] | return #[]
  let #[wImpl, wDone, wPanic, wOut, wRan, wides] := idents wide #["implementation", "Step.done", "Step.panic", "Step.exhausted", "ran0", "wides"] | return #[]
  let #[tImpl, tRun, tStep, tNext, tDone, tPanic, tabled] := idents table
    #["implementation", "run", "step", "Step.next", "Step.done", "Step.panic", "tabled"] | return #[]
  let some value := ((← getEnv).find? (func ++ `entry)).bind (·.value?) | return #[]
  let some mk := (value.getUsedConstants.find? fun c => c.isStr && c.getString! == "mk") | return #[]
  let (first, last) := (mk.getPrefix ++ `f_start, mk.getPrefix ++ `f_end)
  let #[mk, first, last] := #[mk, first, last].map fun n => mkIdent (`_root_ ++ n) | return #[]
  let follow := mkIdent `Vergo.Run.bind
  return #[
    ← `(command| theorem $tabled (r : BitVec 16) (h : 256 ≤ r.toNat) (f : Nat) (hf : 6 ≤ f) : $tImpl r f = $tDone (space r.toNat) :=
      table_run $tNext $tDone $tPanic r h ($tRun r)
        (by intro f a b h; have h : $tStep r a = _ := h; rw [$tRun:ident, h])
        (by intro f a x h; have h : $tStep r a = _ := h; rw [$tRun:ident, h]) f hf),
    ← `(command| theorem $wides (v : Nat) (h : v ≤ 1114111) (big : 256 ≤ v) (f : Nat) (hf : 6 ≤ f) : $wImpl v f = $wDone (space v) :=
      wide_eq $wDone (fun b k => $follow ($wRan ($tImpl b f)) k $wPanic $wOut) v h big (fun b hb k => by
        show $follow ($wRan ($tImpl b f)) k $wPanic $wOut = _
        rw [$tabled:ident b hb f hf]; rfl)),
    ← `(command| theorem $spaces (v : Nat) (h : v ≤ 1114111) (f : Nat) (hf : 6 ≤ f) : $sImpl v f = $sDone (space v) :=
      space_eq $sDone (fun r k => $follow ($sRan ($wImpl r f)) k $sPanic $sOut) v h (fun big k => by
        show $follow ($sRan ($wImpl v f)) k $sPanic $sOut = _
        rw [$wides:ident v h big f hf]; rfl)),
    ← `(command| theorem $cuts (s : Text) (h : (s.length : Int) ≤ 9223372036854775807) (f : Nat) (hf : 2 * s.length + 10 ≤ f) : $fImpl s f = $fDone (fields s) :=
      func_run $fNext $fDone $fPanic (fun r k => $follow ($fRan ($sImpl r f)) k $fPanic $fOut) $mk $first $last (run := $fRun s f) h
        (fun _ _ => rfl) (fun _ _ => rfl)
        (by intro g s0 s1 s2 s3 s4 t0 t1 t2 t3 t4 h; have h : $fStep s f s0 s1 s2 s3 s4 = _ := h; rw [$fRun:ident, h])
        (by intro g s0 s1 s2 s3 s4 x h; have h : $fStep s f s0 s1 s2 s3 s4 = _ := h; rw [$fRun:ident, h])
        (fun v hv k => by
          show $follow ($fRan ($sImpl v f)) k $fPanic $fOut = _
          rw [$spaces:ident v hv f (by omega)]; rfl) f (by omega)),
    ← `(command| theorem $written (s : Text) (h : (s.length : Int) ≤ 9223372036854775807) (f : Nat) (hf : 4 * s.length + 10 ≤ f) : $impl s f = $done (fields s) := by
      have t : $bytes = whites := by decide
      exact fields_run $next $done $panic (fun k => $follow ($ran ($fImpl s f)) k $panic $out) (run := $run s f) h
        (by intro g s0 s1 s2 s3 s4 s5 s6 t0 t1 t2 t3 t4 t5 t6 h; rw [← t] at h; have h : $step s f s0 s1 s2 s3 s4 s5 s6 = _ := h; rw [$run:ident, h])
        (by intro g s0 s1 s2 s3 s4 s5 s6 x h; rw [← t] at h; have h : $step s f s0 s1 s2 s3 s4 s5 s6 = _ := h; rw [$run:ident, h])
        (fun k => by
          show $follow ($ran ($fImpl s f)) k $panic $out = _
          rw [$cuts:ident s h f (by omega)]; rfl) f hf)]

elab "link_fields " n:ident : command => do linkFunction (← links n.getId)

end RuleFields
