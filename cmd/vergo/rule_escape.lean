import RuleText
import RuleSplit

/- What net/url's escape returns, and so url.QueryEscape and url.PathEscape.

   Go first counts the bytes that need an escape. Without any it returns the
   string itself. Otherwise it makes room for the result and fills it. The result
   is `escaped`. This is proved here once, for a copy of the function as Vergo
   models it: with the edits in internal/core/address_source.go, so with one slice
   for short and long results. A proof of a rule has to show that an int can hold
   three times the length of the string. -/
set_option linter.unusedSimpArgs false
namespace RuleEscape
open Lean Meta Elab Tactic RuleArithmetic RuleText

/-- Go's table: for each byte, the modes that leave it as it is. -/
def kept : List Nat := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 12, 0, 95, 0, 95, 12, 76, 76, 76, 95, 93, 127, 
  127, 65, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 79, 93, 12, 95, 12, 64, 67, 255, 255, 255, 255, 255, 255, 127, 127, 127, 127, 127, 127, 
  127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 12, 0, 12, 0, 127, 0, 255, 255, 255, 255, 255, 255, 127, 127, 127, 127, 127, 
  127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 0, 0, 127, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 
  0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Go's shouldEscape. -/
def flagged (c mode : BitVec 8) : Bool := decide (((BitVec.ofNat 8 ((kept[c.toNat]?).getD 0)) &&& mode) = 0)

/-- A hexadecimal digit. -/
def digit (n : BitVec 8) : BitVec 8 := (([48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 65, 66, 67, 68, 69, 70] : Text)[n.toNat]?).getD 0

theorem digit_eq (n : BitVec 8) : (([48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 65, 66, 67, 68, 69, 70] : Text)[n.toNat]?).getD 0 = digit n := rfl

/-- What stands for a byte. Mode 32 is that of url.QueryEscape. -/
def one (mode c : BitVec 8) : Text :=
  if c = 32 ∧ mode = 32 then [43] else if flagged c mode then [37, digit (c >>> 4), digit (c &&& 15)] else [c]

/-- What `escape(s, mode)` returns. -/
def escaped (s : Text) (mode : BitVec 8) : Text := s.flatMap (one mode)

theorem escaped_nil (mode : BitVec 8) : escaped [] mode = [] := rfl
theorem escaped_cons (c : BitVec 8) (s : Text) (mode : BitVec 8) : escaped (c :: s) mode = one mode c ++ escaped s mode := by
  unfold escaped; rw [List.flatMap_cons]

/-! ### The function, as Vergo models it -/

section
variable {S : Type} (next : Bool → Bool → Int → Int → Int → Text → Int → Text → S) (done : Text → S) (panic : S)

/-- One pass of the loops. The two flags say which of them runs: first the count,
then the copy, the spaces, or the escapes. -/
def goStep (should : BitVec 8 → BitVec 8 → Bool) (s_ : Text) (mode : BitVec 8) (s0 s1 : Bool) (s2 s3 s4 : Int) (s5 : Text) (s6 : Int) (s7 : Text) : S :=
    (if s0 then (if s1 then (if (BitVec.ofInt 64 (1 + s3)).toInt < s4 then (if 0 ≤ (BitVec.ofInt 64 (1 + s3)).toInt ∧ (BitVec.ofInt 64 (1 + s3)).toInt <
    (s5.length : Int) then (if ((s5[(BitVec.ofInt 64 (1 + s3)).toInt.toNat]?).getD 0) = 32 then (if mode = 32 then (if 0 ≤ s2 ∧ s2 < (s7.length : Int)
    then (if 0 ≤ s2 ∧ s2 < (s7.length : Int) then (next true true (BitVec.ofInt 64 (1 + s2)).toInt (BitVec.ofInt 64 (1 + s3)).toInt s4 s5 0 (s7.set
    s2.toNat 43)) else panic) else panic) else (if (should ((s5[(BitVec.ofInt 64 (1 + s3)).toInt.toNat]?).getD 0) mode) then (if 0 ≤ s2 ∧ s2 < (s7.length
    : Int) then (if 0 ≤ s2 ∧ s2 < (s7.length : Int) then (if 0 ≤ (BitVec.ofNat 64 ((((s5[(BitVec.ofInt 64 (1 + s3)).toInt.toNat]?).getD 0) : BitVec 8) >>>
    (4 : Nat)).toNat).toInt ∧ (BitVec.ofNat 64 ((((s5[(BitVec.ofInt 64 (1 + s3)).toInt.toNat]?).getD 0) : BitVec 8) >>> (4 : Nat)).toNat).toInt < (([48,
    49, 50, 51, 52, 53, 54, 55, 56, 57, 65, 66, 67, 68, 69, 70] : List (BitVec 8)).length : Int) then (if 0 ≤ (BitVec.ofInt 64 (1 + s2)).toInt ∧
    (BitVec.ofInt 64 (1 + s2)).toInt < ((s7.set s2.toNat 37).length : Int) then (if 0 ≤ (BitVec.ofInt 64 (1 + s2)).toInt ∧ (BitVec.ofInt 64 (1 +
    s2)).toInt < ((s7.set s2.toNat 37).length : Int) then (if 0 ≤ (BitVec.ofNat 64 (((s5[(BitVec.ofInt 64 (1 + s3)).toInt.toNat]?).getD 0) &&&
    15).toNat).toInt ∧ (BitVec.ofNat 64 (((s5[(BitVec.ofInt 64 (1 + s3)).toInt.toNat]?).getD 0) &&& 15).toNat).toInt < (([48, 49, 50, 51, 52, 53, 54, 55,
    56, 57, 65, 66, 67, 68, 69, 70] : List (BitVec 8)).length : Int) then (if 0 ≤ (BitVec.ofInt 64 (2 + s2)).toInt ∧ (BitVec.ofInt 64 (2 + s2)).toInt <
    (s7.length : Int) then (if 0 ≤ (BitVec.ofInt 64 (2 + s2)).toInt ∧ (BitVec.ofInt 64 (2 + s2)).toInt < (s7.length : Int) then (next true true
    (BitVec.ofInt 64 (3 + s2)).toInt (BitVec.ofInt 64 (1 + s3)).toInt s4 s5 0 (((s7.set s2.toNat 37).set (BitVec.ofInt 64 (1 + s2)).toInt.toNat ((([48,
    49, 50, 51, 52, 53, 54, 55, 56, 57, 65, 66, 67, 68, 69, 70] : List (BitVec 8))[(BitVec.ofNat 64 ((((s5[(BitVec.ofInt 64 (1 + s3)).toInt.toNat]?).getD
    0) : BitVec 8) >>> (4 : Nat)).toNat).toInt.toNat]?).getD 0)).set (BitVec.ofInt 64 (2 + s2)).toInt.toNat ((([48, 49, 50, 51, 52, 53, 54, 55, 56, 57,
    65, 66, 67, 68, 69, 70] : List (BitVec 8))[(BitVec.ofNat 64 (((s5[(BitVec.ofInt 64 (1 + s3)).toInt.toNat]?).getD 0) &&& 15).toNat).toInt.toNat]?).getD
    0))) else panic) else panic) else panic) else panic) else panic) else panic) else panic) else panic) else (if 0 ≤ s2 ∧ s2 < (s7.length : Int) then (if
    0 ≤ s2 ∧ s2 < (s7.length : Int) then (next true true (BitVec.ofInt 64 (1 + s2)).toInt (BitVec.ofInt 64 (1 + s3)).toInt s4 s5 0 (s7.set s2.toNat
    ((s5[(BitVec.ofInt 64 (1 + s3)).toInt.toNat]?).getD 0))) else panic) else panic))) else (if (should ((s5[(BitVec.ofInt 64 (1 +
    s3)).toInt.toNat]?).getD 0) mode) then (if 0 ≤ s2 ∧ s2 < (s7.length : Int) then (if 0 ≤ s2 ∧ s2 < (s7.length : Int) then (if 0 ≤ (BitVec.ofNat 64
    ((((s5[(BitVec.ofInt 64 (1 + s3)).toInt.toNat]?).getD 0) : BitVec 8) >>> (4 : Nat)).toNat).toInt ∧ (BitVec.ofNat 64 ((((s5[(BitVec.ofInt 64 (1 +
    s3)).toInt.toNat]?).getD 0) : BitVec 8) >>> (4 : Nat)).toNat).toInt < (([48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 65, 66, 67, 68, 69, 70] : List
    (BitVec 8)).length : Int) then (if 0 ≤ (BitVec.ofInt 64 (1 + s2)).toInt ∧ (BitVec.ofInt 64 (1 + s2)).toInt < ((s7.set s2.toNat 37).length : Int) then
    (if 0 ≤ (BitVec.ofInt 64 (1 + s2)).toInt ∧ (BitVec.ofInt 64 (1 + s2)).toInt < ((s7.set s2.toNat 37).length : Int) then (if 0 ≤ (BitVec.ofNat 64
    (((s5[(BitVec.ofInt 64 (1 + s3)).toInt.toNat]?).getD 0) &&& 15).toNat).toInt ∧ (BitVec.ofNat 64 (((s5[(BitVec.ofInt 64 (1 + s3)).toInt.toNat]?).getD
    0) &&& 15).toNat).toInt < (([48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 65, 66, 67, 68, 69, 70] : List (BitVec 8)).length : Int) then (if 0 ≤
    (BitVec.ofInt 64 (2 + s2)).toInt ∧ (BitVec.ofInt 64 (2 + s2)).toInt < (s7.length : Int) then (if 0 ≤ (BitVec.ofInt 64 (2 + s2)).toInt ∧ (BitVec.ofInt
    64 (2 + s2)).toInt < (s7.length : Int) then (next true true (BitVec.ofInt 64 (3 + s2)).toInt (BitVec.ofInt 64 (1 + s3)).toInt s4 s5 0 (((s7.set
    s2.toNat 37).set (BitVec.ofInt 64 (1 + s2)).toInt.toNat ((([48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 65, 66, 67, 68, 69, 70] : List (BitVec
    8))[(BitVec.ofNat 64 ((((s5[(BitVec.ofInt 64 (1 + s3)).toInt.toNat]?).getD 0) : BitVec 8) >>> (4 : Nat)).toNat).toInt.toNat]?).getD 0)).set
    (BitVec.ofInt 64 (2 + s2)).toInt.toNat ((([48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 65, 66, 67, 68, 69, 70] : List (BitVec 8))[(BitVec.ofNat 64
    (((s5[(BitVec.ofInt 64 (1 + s3)).toInt.toNat]?).getD 0) &&& 15).toNat).toInt.toNat]?).getD 0))) else panic) else panic) else panic) else panic) else
    panic) else panic) else panic) else panic) else (if 0 ≤ s2 ∧ s2 < (s7.length : Int) then (if 0 ≤ s2 ∧ s2 < (s7.length : Int) then (next true true
    (BitVec.ofInt 64 (1 + s2)).toInt (BitVec.ofInt 64 (1 + s3)).toInt s4 s5 0 (s7.set s2.toNat ((s5[(BitVec.ofInt 64 (1 + s3)).toInt.toNat]?).getD 0)))
    else panic) else panic))) else panic) else (done s7)) else (if s2 < (s_.length : Int) then (if 0 ≤ s2 ∧ s2 < (s_.length : Int) then (if
    ((s_[s2.toNat]?).getD 0) = 32 then (if 0 ≤ s2 ∧ s2 < (s7.length : Int) then (if 0 ≤ s2 ∧ s2 < (s7.length : Int) then (next true false (BitVec.ofInt 64
    (1 + s2)).toInt 0 0 ([] : List (BitVec 8)) 0 (s7.set s2.toNat 43)) else panic) else panic) else (next true false (BitVec.ofInt 64 (1 + s2)).toInt 0 0
    ([] : List (BitVec 8)) 0 s7)) else panic) else (done s7))) else (if s1 then (if s2 < (s7.length : Int) then (if s2 < (s_.length : Int) then (if 0 ≤ s2
    ∧ s2 < (s_.length : Int) then (if 0 ≤ s2 ∧ s2 < (s7.length : Int) then (if 0 ≤ s2 ∧ s2 < (s7.length : Int) then (next false true (BitVec.ofInt 64 (1 +
    s2)).toInt 0 0 ([] : List (BitVec 8)) 0 (s7.set s2.toNat ((s_[s2.toNat]?).getD 0))) else panic) else panic) else panic) else (next true false 0 0 0
    ([] : List (BitVec 8)) 0 s7)) else (next true false 0 0 0 ([] : List (BitVec 8)) 0 s7)) else (if (BitVec.ofInt 64 (1 + s4)).toInt < s6 then (if 0 ≤
    (BitVec.ofInt 64 (1 + s4)).toInt ∧ (BitVec.ofInt 64 (1 + s4)).toInt < (s5.length : Int) then (if (should ((s5[(BitVec.ofInt 64 (1 +
    s4)).toInt.toNat]?).getD 0) mode) then (if ((s5[(BitVec.ofInt 64 (1 + s4)).toInt.toNat]?).getD 0) = 32 then (if mode = 32 then (next false false
    (BitVec.ofInt 64 (1 + s2)).toInt s3 (BitVec.ofInt 64 (1 + s4)).toInt s5 s6 ([] : List (BitVec 8))) else (next false false s2 (BitVec.ofInt 64 (1 +
    s3)).toInt (BitVec.ofInt 64 (1 + s4)).toInt s5 s6 ([] : List (BitVec 8)))) else (next false false s2 (BitVec.ofInt 64 (1 + s3)).toInt (BitVec.ofInt 64
    (1 + s4)).toInt s5 s6 ([] : List (BitVec 8)))) else (next false false s2 s3 (BitVec.ofInt 64 (1 + s4)).toInt s5 s6 ([] : List (BitVec 8)))) else
    panic) else (if s2 = 0 then (if s3 = 0 then (done s_) else (if 0 ≤ (BitVec.ofInt 64 ((s_.length : Int) + (BitVec.ofInt 64 (2 * s3)).toInt)).toInt ∧
    (BitVec.ofInt 64 ((s_.length : Int) + (BitVec.ofInt 64 (2 * s3)).toInt)).toInt ≤ ((BitVec.ofInt 64 ((s_.length : Int) + (BitVec.ofInt 64 (2 *
    s3)).toInt)).toInt : Int) then (if s3 = 0 then (next false true 0 0 0 ([] : List (BitVec 8)) 0 (List.replicate (Int.toNat (BitVec.ofInt 64 ((s_.length
    : Int) + (BitVec.ofInt 64 (2 * s3)).toInt)).toInt) 0 : List (BitVec 8))) else (next true true 0 (-1) (s_.length : Int) s_ 0 (List.replicate (Int.toNat
    (BitVec.ofInt 64 ((s_.length : Int) + (BitVec.ofInt 64 (2 * s3)).toInt)).toInt) 0 : List (BitVec 8)))) else panic)) else (if 0 ≤ (BitVec.ofInt 64
    ((s_.length : Int) + (BitVec.ofInt 64 (2 * s3)).toInt)).toInt ∧ (BitVec.ofInt 64 ((s_.length : Int) + (BitVec.ofInt 64 (2 * s3)).toInt)).toInt ≤
    ((BitVec.ofInt 64 ((s_.length : Int) + (BitVec.ofInt 64 (2 * s3)).toInt)).toInt : Int) then (if s3 = 0 then (next false true 0 0 0 ([] : List (BitVec
    8)) 0 (List.replicate (Int.toNat (BitVec.ofInt 64 ((s_.length : Int) + (BitVec.ofInt 64 (2 * s3)).toInt)).toInt) 0 : List (BitVec 8))) else (next true
    true 0 (-1) (s_.length : Int) s_ 0 (List.replicate (Int.toNat (BitVec.ofInt 64 ((s_.length : Int) + (BitVec.ofInt 64 (2 * s3)).toInt)).toInt) 0 : List
    (BitVec 8)))) else panic)))))

theorem space_flagged : flagged 32 32 = true := by decide

/-- How many bytes become a plus, and how many an escape. -/
def spaces (mode : BitVec 8) (s : Text) : Nat := s.countP fun c => decide (c = 32 ∧ mode = 32)
def hexes (mode : BitVec 8) (s : Text) : Nat := s.countP fun c => flagged c mode && !decide (c = 32 ∧ mode = 32)

/-- The three things that can stand for a byte. -/
theorem kinds (mode c : BitVec 8) :
    ((c = 32 ∧ mode = 32) ∧ flagged c mode = true ∧ one mode c = [43] ∧ ∀ s, spaces mode (c :: s) = spaces mode s + 1 ∧ hexes mode (c :: s) = hexes mode s) ∨
    (¬ (c = 32 ∧ mode = 32) ∧ flagged c mode = true ∧ one mode c = [37, digit (c >>> 4), digit (c &&& 15)] ∧
      ∀ s, spaces mode (c :: s) = spaces mode s ∧ hexes mode (c :: s) = hexes mode s + 1) ∨
    (¬ (c = 32 ∧ mode = 32) ∧ flagged c mode = false ∧ one mode c = [c] ∧ ∀ s, spaces mode (c :: s) = spaces mode s ∧ hexes mode (c :: s) = hexes mode s) := by
  unfold one spaces hexes
  by_cases h : c = 32 ∧ mode = 32
  · have f : flagged c mode = true := by rw [h.1, h.2]; exact space_flagged
    exact .inl ⟨h, f, if_pos h, fun s => by simp [List.countP_cons, h]⟩
  · cases f : flagged c mode
    · exact .inr (.inr ⟨h, rfl, by rw [if_neg h, if_neg (by decide)], fun s => by simp only [List.countP_cons, decide_eq_false h, f]; simp⟩)
    · exact .inr (.inl ⟨h, rfl, by rw [if_neg h, if_pos rfl], fun s => by simp only [List.countP_cons, decide_eq_false h, f]; simp⟩)

theorem one_length (mode c : BitVec 8) : 1 ≤ (one mode c).length ∧ (one mode c).length ≤ 3 := by
  rcases kinds mode c with ⟨_, _, e, _⟩ | ⟨_, _, e, _⟩ | ⟨_, _, e, _⟩ <;> rw [e] <;> simp

theorem escaped_length (mode : BitVec 8) (s : Text) : (escaped s mode).length = s.length + 2 * hexes mode s := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    rw [escaped_cons, List.length_append, ih, List.length_cons]
    rcases kinds mode c with ⟨_, _, e, h⟩ | ⟨_, _, e, h⟩ | ⟨_, _, e, h⟩ <;> rw [e, (h s).2] <;> simp <;> omega

theorem hexes_le (mode : BitVec 8) (s : Text) : spaces mode s + hexes mode s ≤ s.length := by
  induction s with
  | nil => simp [spaces, hexes]
  | cons c s ih =>
    rw [List.length_cons]
    rcases kinds mode c with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> rw [(h s).1, (h s).2] <;> omega

/-- Nothing changes if no byte needs an escape. -/
theorem escaped_same (mode : BitVec 8) (s : Text) (h : ∀ c ∈ s, flagged c mode = false) : escaped s mode = s := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    have a := h c (List.mem_cons_self ..)
    rw [escaped_cons, ih fun d m => h d (List.mem_cons_of_mem _ m)]
    rcases kinds mode c with ⟨_, f, _⟩ | ⟨_, f, _⟩ | ⟨_, _, e, _⟩
    · rw [a] at f; cases f
    · rw [a] at f; cases f
    · rw [e]; rfl
theorem escaped_none (mode : BitVec 8) (s : Text) (h : spaces mode s = 0 ∧ hexes mode s = 0) : escaped s mode = s := by
  refine escaped_same mode s fun c m => ?_
  unfold spaces hexes at h
  have a := List.countP_eq_zero.mp h.1 c m
  have b := List.countP_eq_zero.mp h.2 c m
  simp only [decide_eq_true_eq] at a
  cases f : flagged c mode
  · rfl
  · rw [f, decide_eq_false a] at b; exact absurd rfl b

theorem quarter (n : Nat) (h : n < 16) : (BitVec.ofNat 64 n).toInt = n := by
  rw [toInt_nat, RuleSplit.wrap _ (by omega)]
theorem high (c : BitVec 8) : (c >>> 4).toNat < 16 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := c.isLt; omega
theorem low (c : BitVec 8) : (c &&& 15).toNat < 16 := by
  rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem put (a w : Text) (x y : BitVec 8) : (a ++ x :: w).set a.length y = a ++ y :: w := by simp
theorem put1 (a w : Text) (u x y : BitVec 8) : (a ++ u :: x :: w).set (a.length + 1) y = a ++ u :: y :: w := by
  rw [List.set_append_right _ _ (by omega), show a.length + 1 - a.length = 1 by omega]; rfl
theorem put2 (a w : Text) (u v x y : BitVec 8) : (a ++ u :: v :: x :: w).set (a.length + 2) y = a ++ u :: v :: y :: w := by
  rw [List.set_append_right _ _ (by omega), show a.length + 2 - a.length = 2 by omega]; rfl
theorem get (a w : Text) (x : BitVec 8) : (((a ++ x :: w)[a.length]?).getD 0) = x := by simp

theorem plus1 (n : Nat) (h : n + 1 ≤ 9223372036854775807) : (BitVec.ofInt 64 (1 + (n : Int))).toInt = ((n + 1 : Nat) : Int) := by
  rw [RuleSplit.wrap _ (by omega)]; omega
theorem plus2 (n : Nat) (h : n + 2 ≤ 9223372036854775807) : (BitVec.ofInt 64 (2 + (n : Int))).toInt = ((n + 2 : Nat) : Int) := by
  rw [RuleSplit.wrap _ (by omega)]; omega
theorem plus3 (n : Nat) (h : n + 3 ≤ 9223372036854775807) : (BitVec.ofInt 64 (3 + (n : Int))).toInt = ((n + 3 : Nat) : Int) := by
  rw [RuleSplit.wrap _ (by omega)]; omega
theorem before_plus (n : Nat) (h : n ≤ 9223372036854775807) : (BitVec.ofInt 64 (1 + ((n : Int) - 1))).toInt = (n : Int) := by
  rw [RuleSplit.wrap _ (by omega)]; omega

variable {mode : BitVec 8} {should : BitVec 8 → BitVec 8 → Bool} (hs : ∀ c, should c mode = flagged c mode) {s : Text}
  {run : Nat → Bool → Bool → Int → Int → Int → Text → Int → Text → S} (size : 3 * s.length ≤ 9223372036854775807)
  (goes : ∀ f s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 t3 t4 t5 t6 t7, goStep next done panic should s mode s0 s1 s2 s3 s4 s5 s6 s7 = next t0 t1 t2 t3 t4 t5 t6 t7 →
    run (f + 1) s0 s1 s2 s3 s4 s5 s6 s7 = run f t0 t1 t2 t3 t4 t5 t6 t7)
  (ends : ∀ f s0 s1 s2 s3 s4 s5 s6 s7 r, goStep next done panic should s mode s0 s1 s2 s3 s4 s5 s6 s7 = done r → run (f + 1) s0 s1 s2 s3 s4 s5 s6 s7 = done r)

include hs size goes in
/-- The first loop counts. -/
theorem counts (u p : Text) (e : s = p ++ u) (a b f : Nat) (few : a + b ≤ p.length) :
    run (f + u.length) false false a b ((p.length : Int) - 1) s s.length [] =
      run f false false (a + spaces mode u : Nat) (b + hexes mode u : Nat) ((s.length : Int) - 1) s s.length [] := by
  induction u generalizing p a b with
  | nil => rw [e]; simp [spaces, hexes]
  | cons c u ih =>
    have l : s.length = p.length + (u.length + 1) := by rw [e]; simp
    have i1 := before_plus p.length (by omega)
    have i2 : ((s[p.length]?).getD 0) = c := by rw [e]; exact get ..
    have a1 := plus1 a (by omega)
    have b1 := plus1 b (by omega)
    have c1 : (p.length : Int) < (s.length : Int) := by omega
    have c2 : 0 ≤ (p.length : Int) := by omega
    have j : (((p ++ [c]).length : Nat) : Int) - 1 = p.length := by simp
    have e' : s = p ++ [c] ++ u := by rw [e]; simp
    have ih := fun a b h => ih (p ++ [c]) e' a b (by rw [List.length_append]; exact h)
    rw [j] at ih
    rw [List.length_cons, ← Nat.add_assoc]
    rcases kinds mode c with ⟨h, g, _, n⟩ | ⟨h, g, _, n⟩ | ⟨h, g, _, n⟩ <;> rw [(n u).1, (n u).2]
    · have g := (hs c).trans g
      rw [h.1, h.2] at g
      rw [Nat.add_comm (spaces mode u), ← Nat.add_assoc a, ← ih (a + 1) b (by simp; omega)]
      refine goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
      simp only [goStep, i1, i2, a1, c1, c2, hs, g, h.1, h.2, if_true, if_false, and_self, Bool.false_eq_true, Int.toNat_natCast]
    · rw [Nat.add_comm (hexes mode u), ← Nat.add_assoc b, ← ih a (b + 1) (by simp; omega)]
      refine goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
      by_cases h1 : c = 32
      · have h2 : ¬ mode = 32 := fun x => h ⟨h1, x⟩
        have g := (hs c).trans g
        subst h1
        simp only [goStep, i1, i2, b1, c1, c2, g, h2, if_true, if_false, and_self, Bool.false_eq_true, Int.toNat_natCast]
      · simp only [goStep, i1, i2, b1, c1, c2, hs, g, h1, if_true, if_false, and_self, Bool.false_eq_true, Int.toNat_natCast]
    · rw [← ih a b (by simp; omega)]
      refine goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
      simp only [goStep, i1, i2, c1, c2, hs, g, if_true, if_false, and_self, Bool.false_eq_true, Int.toNat_natCast]

include size goes in
/-- The second loop copies the string. -/
theorem copies (u p w : Text) (e : s = p ++ u) (l : w.length = u.length) (f : Nat) :
    run (f + u.length + 1) false true p.length 0 0 [] 0 (p ++ w) = run f true false 0 0 0 [] 0 s := by
  induction u generalizing p w with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp l
    rw [e]
    refine goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
    have c : ¬ (p.length : Int) < ((p ++ []).length : Int) := by simp
    simp only [goStep, c, if_true, if_false, Bool.false_eq_true]
  | cons c u ih =>
    obtain ⟨x, w, rfl⟩ : ∃ x v, w = x :: v := by cases w with
      | nil => simp at l
      | cons x v => exact ⟨x, v, rfl⟩
    have n : s.length = p.length + (u.length + 1) := by rw [e]; simp
    have i1 := plus1 p.length (by omega)
    have i2 : ((s[p.length]?).getD 0) = c := by rw [e]; exact get ..
    have c1 : (p.length : Int) < (s.length : Int) := by omega
    have c2 : (p.length : Int) < ((p ++ x :: w).length : Int) := by simp; omega
    have c3 : 0 ≤ (p.length : Int) := by omega
    have p1 := put p w x c
    have ih := ih (p ++ [c]) w (by rw [e]; simp) (by simpa using l)
    rw [List.length_append, List.append_assoc] at ih
    rw [List.length_cons, ← Nat.add_assoc, ← ih]
    refine goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
    simp only [goStep, i1, i2, c1, c2, c3, if_true, if_false, and_self, Bool.false_eq_true, Int.toNat_natCast, p1, Int.natCast_one,
      List.length_singleton, List.singleton_append]

include size goes ends in
/-- The third loop writes a plus for each space, if nothing else needs an escape. -/
theorem pluses (u p : Text) (q : Text) (e : s = q ++ u) (l : p.length = q.length) (query : mode = 32) (no : hexes mode u = 0) (f : Nat) :
    run (f + u.length + 1) true false p.length 0 0 [] 0 (p ++ u) = done (p ++ escaped u mode) := by
  induction u generalizing p q with
  | nil =>
    refine ends _ _ _ _ _ _ _ _ _ _ ?_
    have c : ¬ (p.length : Int) < (s.length : Int) := by rw [e]; simp; omega
    simp only [goStep, c, if_true, if_false, Bool.false_eq_true, escaped_nil]
  | cons c u ih =>
    have n : s.length = p.length + (u.length + 1) := by rw [e]; simp; omega
    have i1 := plus1 p.length (by omega)
    have i2 : ((s[p.length]?).getD 0) = c := by rw [l, e]; exact get ..
    have c1 : (p.length : Int) < (s.length : Int) := by omega
    have c2 : (p.length : Int) < ((p ++ c :: u).length : Int) := by simp; omega
    have c3 : 0 ≤ (p.length : Int) := by omega
    have ih := ih (p ++ one mode c) (q ++ [c]) (by rw [e]; simp)
    rw [List.length_cons, ← Nat.add_assoc, escaped_cons, ← List.append_assoc]
    rcases kinds mode c with ⟨h, g, o, m⟩ | ⟨h, g, o, m⟩ | ⟨h, g, o, m⟩ <;> rw [(m u).2] at no
    · rw [← ih (by rw [o]; simp [l]) no, o, List.length_append, List.append_assoc]
      refine goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
      have p1 := put p u c 43
      rw [h.1] at p1 i2 c2 ⊢
      simp only [goStep, i1, i2, c1, c2, c3, if_true, if_false, and_self, Bool.false_eq_true, Int.toNat_natCast, p1, Int.natCast_one,
        List.length_singleton, List.singleton_append]
    · omega
    · rw [← ih (by rw [o]; simp [l]) no, o, List.length_append, List.append_assoc]
      refine goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
      have h1 : ¬ c = 32 := fun x => h ⟨x, query⟩
      simp only [goStep, i1, i2, c1, c3, h1, Int.toNat_natCast, if_true, if_false, and_self, Bool.false_eq_true, Int.natCast_one,
        List.length_singleton, List.singleton_append]

theorem split1 {w : Text} {n : Nat} (h : w.length = n + 1) : ∃ x v, w = x :: v ∧ v.length = n := by
  cases w with
  | nil => simp at h
  | cons x v => exact ⟨x, v, rfl, by simpa using h⟩

include hs size goes ends in
/-- The last loop writes the result. -/
theorem writes (u p q w : Text) (e : s = q ++ u) (l : p.length + (escaped u mode).length ≤ 3 * s.length) (r : w.length = (escaped u mode).length) (f : Nat) :
    run (f + u.length + 1) true true p.length ((q.length : Int) - 1) s.length s 0 (p ++ w) = done (p ++ escaped u mode) := by
  induction u generalizing p q w with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp r
    refine ends _ _ _ _ _ _ _ _ _ _ ?_
    have n : s.length = q.length := by rw [e]; simp
    have i1 := before_plus q.length (by omega)
    have c : ¬ (q.length : Int) < (s.length : Int) := by omega
    simp only [goStep, i1, c, if_true, if_false, escaped_nil]
  | cons c u ih =>
    have n : s.length = q.length + (u.length + 1) := by rw [e]; simp
    have i1 := before_plus q.length (by omega)
    have i2 : ((s[q.length]?).getD 0) = c := by rw [e]; exact get ..
    have c1 : (q.length : Int) < (s.length : Int) := by omega
    have c2 : 0 ≤ (q.length : Int) := by omega
    have c3 : 0 ≤ (p.length : Int) := by omega
    have j : (((q ++ [c]).length : Nat) : Int) - 1 = q.length := by simp
    rw [escaped_cons, List.length_append] at l r
    have ih := fun v => ih (p ++ one mode c) (q ++ [c]) v (by rw [e]; simp) (by rw [List.length_append]; omega)
    rw [j] at ih
    rw [List.length_cons, ← Nat.add_assoc, escaped_cons, ← List.append_assoc]
    rcases kinds mode c with ⟨h, g, o, _⟩ | ⟨h, g, o, _⟩ | ⟨h, g, o, _⟩ <;> rw [o] at l r ih ⊢
    · obtain ⟨x, w, rfl, r'⟩ := split1 (n := (escaped u mode).length) (by rw [r]; simp; omega)
      have j1 := plus1 p.length (by simp at l; omega)
      have c4 : (p.length : Int) < ((p ++ x :: w).length : Int) := by simp; omega
      have p1 := put p w x 43
      rw [← ih w r', List.length_append, List.append_assoc]
      refine goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
      simp only [goStep, i1, i2, j1, c1, c2, c3, c4, h.1, h.2, if_true, if_false, and_self, Int.toNat_natCast, p1, Int.natCast_one,
        List.length_singleton, List.singleton_append]
    · obtain ⟨x, w, rfl, r1⟩ := split1 (n := (escaped u mode).length + 2) (by rw [r]; simp; omega)
      obtain ⟨y, w, rfl, r2⟩ := split1 (n := (escaped u mode).length + 1) r1
      obtain ⟨z, w, rfl, r'⟩ := split1 r2
      simp only [List.length_cons, List.length_nil] at l
      have j1 := plus1 p.length (by omega)
      have j2 := plus2 p.length (by omega)
      have j3 := plus3 p.length (by omega)
      have m : (p ++ x :: y :: z :: w).length = p.length + 3 + w.length := by simp; omega
      have m1 : (p ++ 37 :: y :: z :: w).length = p.length + 3 + w.length := by simp; omega
      have c4 : (p.length : Int) < ((p.length + 3 + w.length : Nat) : Int) := by omega
      have c5 : ((p.length + 1 : Nat) : Int) < ((p.length + 3 + w.length : Nat) : Int) := by omega
      have c6 : ((p.length + 2 : Nat) : Int) < ((p.length + 3 + w.length : Nat) : Int) := by omega
      have p1 := put p (y :: z :: w) x 37
      have p2 := put1 p (z :: w) 37 y (digit (c >>> 4))
      have p3 := put2 p w 37 (digit (c >>> 4)) z (digit (c &&& 15))
      have d1 := quarter _ (high c)
      have d2 := quarter _ (low c)
      have d3 : ((c >>> 4).toNat : Int) < ((16 : Nat) : Int) := by have := high c; omega
      have d4 : ((c &&& 15).toNat : Int) < ((16 : Nat) : Int) := by have := low c; omega
      have nn := fun k : Nat => Int.natCast_nonneg k
      rw [← ih w r', List.length_append, List.append_assoc]
      refine goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
      by_cases h1 : c = 32
      · have h2 : ¬ mode = 32 := fun x => h ⟨h1, x⟩
        have g := (hs c).trans g
        subst h1
        simp only [goStep, i1, i2, j1, j2, j3, c1, c2, c3, c4, c5, c6, g, h2, d1, d2, d3, d4, m, m1, nn, if_true, if_false, and_self, Int.toNat_natCast,
          p1, p2, p3, digit_eq, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, List.cons_append, List.nil_append]
      · simp only [goStep, i1, i2, j1, j2, j3, c1, c2, c3, c4, c5, c6, hs, g, h1, d1, d2, d3, d4, m, m1, nn, if_true, if_false, and_self, Int.toNat_natCast,
          p1, p2, p3, digit_eq, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, List.cons_append, List.nil_append]
    · obtain ⟨x, w, rfl, r'⟩ := split1 (n := (escaped u mode).length) (by rw [r]; simp; omega)
      have j1 := plus1 p.length (by simp at l; omega)
      have c4 : (p.length : Int) < ((p ++ x :: w).length : Int) := by simp; omega
      have p1 := put p w x c
      rw [← ih w r', List.length_append, List.append_assoc]
      refine goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
      by_cases h1 : c = 32
      · have h2 : ¬ mode = 32 := fun x => h ⟨h1, x⟩
        have g := (hs c).trans g
        subst h1
        simp only [goStep, i1, i2, j1, c1, c2, c3, c4, h2, g, if_true, if_false, and_self, Int.toNat_natCast, p1, Bool.false_eq_true,
          List.length_singleton, List.singleton_append]
      · simp only [goStep, i1, i2, j1, c1, c2, c3, c4, h1, hs, g, if_true, if_false, and_self, Int.toNat_natCast, p1, Bool.false_eq_true,
          List.length_singleton, List.singleton_append]

include hs size goes ends in
/-- Go's escape returns `escaped`. -/
theorem escapes (whole : Nat → S) (start : ∀ f, whole f = run f false false 0 0 (-1) s s.length []) (f : Nat) (hf : 3 * s.length + 3 ≤ f) :
    whole f = done (escaped s mode) := by
  have few := hexes_le mode s
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 + s.length := ⟨f - s.length - 1, by omega⟩
  have := counts next done panic hs size goes s [] rfl 0 0 (f + 1) (Nat.le_refl _)
  rw [start]
  refine Eq.trans this ?_
  rw [Nat.zero_add, Nat.zero_add]
  have i1 := before_plus s.length (by omega)
  have c : ¬ (s.length : Int) < (s.length : Int) := by omega
  by_cases h0 : hexes mode s = 0
  · by_cases s0 : spaces mode s = 0
    · rw [escaped_none mode s ⟨s0, h0⟩]
      refine ends _ _ _ _ _ _ _ _ _ _ ?_
      simp only [goStep, i1, c, s0, h0, if_true, if_false, Bool.false_eq_true, Int.natCast_zero]
    · have query : mode = 32 := by
        have ⟨x, _, hx⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero s0)
        exact (of_decide_eq_true hx).2
      have s1 : ¬ ((spaces mode s : Nat) : Int) = 0 := by omega
      have z : (BitVec.ofInt 64 ((s.length : Int) + (BitVec.ofInt 64 (2 * 0)).toInt)).toInt = s.length := by
        rw [show (BitVec.ofInt 64 (2 * 0)).toInt = 0 from rfl, RuleSplit.wrap _ (by omega)]; omega
      have a := copies next done panic size goes s [] (List.replicate s.length 0) rfl (by simp) (f - s.length - 1)
      have b := pluses next done panic size goes ends s [] [] rfl rfl query h0 (f - s.length - 1 - s.length - 1)
      rw [show f - s.length - 1 - s.length - 1 + s.length + 1 = f - s.length - 1 by omega] at b
      rw [show f - s.length - 1 + s.length + 1 = f by omega] at a
      refine Eq.trans ?_ (a.trans b)
      refine goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
      have c1 : 0 ≤ (s.length : Int) ∧ (s.length : Int) ≤ (s.length : Int) := by omega
      simp only [goStep, i1, c, s1, h0, z, c1, if_true, if_false, Bool.false_eq_true, Int.natCast_zero, Int.toNat_natCast, and_self, List.nil_append, List.length_nil]
  · have s1 : ¬ ((hexes mode s : Nat) : Int) = 0 := by omega
    have z : (BitVec.ofInt 64 ((s.length : Int) + (BitVec.ofInt 64 (2 * ((hexes mode s : Nat) : Int))).toInt)).toInt = ((escaped s mode).length : Int) := by
      rw [RuleSplit.wrap (2 * _) (by omega), RuleSplit.wrap _ (by omega), escaped_length]; omega
    have len := escaped_length mode s
    have a := writes next done panic hs size goes ends s [] [] (List.replicate (escaped s mode).length 0) rfl (by simp only [List.length_nil]; omega) (by simp) (f - s.length - 1)
    rw [show f - s.length - 1 + s.length + 1 = f by omega] at a
    refine Eq.trans ?_ a
    refine goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
    have c1 : 0 ≤ ((escaped s mode).length : Int) ∧ ((escaped s mode).length : Int) ≤ ((escaped s mode).length : Int) := by omega
    simp only [goStep, i1, c, s1, z, c1, if_true, if_false, Bool.false_eq_true, Int.natCast_zero, Int.toNat_natCast, and_self, List.nil_append, List.length_nil, ite_self, Int.zero_sub]
end

/-! ### Rules about the result -/

def digits : Text := [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 65, 66, 67, 68, 69, 70]
theorem digit_mem {n : BitVec 8} (h : n.toNat < 16) : digit n ∈ digits := by
  show (digits[n.toNat]?).getD 0 ∈ digits
  rw [List.getElem?_eq_getElem (show n.toNat < digits.length from h), Option.getD_some]
  exact List.getElem_mem _

/-- Whether a result can have the byte `c`: it needs no escape, or it is in one. -/
def possible (mode c : BitVec 8) : Bool := !flagged c mode || c == 37 || digits.contains c || (c == 43 && mode == 32)

theorem one_mem {mode b c : BitVec 8} (h : c ∈ one mode b) :
    (c = b ∧ flagged b mode = false) ∨ (c = 43 ∧ b = 32 ∧ mode = 32) ∨ (flagged b mode = true ∧ (c = 37 ∨ c ∈ digits)) := by
  rcases kinds mode b with ⟨m, _, e, _⟩ | ⟨_, f, e, _⟩ | ⟨_, f, e, _⟩ <;> rw [e] at h
  · exact .inr (.inl ⟨List.mem_singleton.mp h, m⟩)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    refine .inr (.inr ⟨f, ?_⟩)
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (h ▸ digit_mem (high b))
    · exact .inr (h ▸ digit_mem (low b))
  · exact .inl ⟨List.mem_singleton.mp h, f⟩

theorem escaped_mem {mode c : BitVec 8} {s : Text} (h : c ∈ escaped s mode) : possible mode c = true := by
  obtain ⟨b, _, h⟩ := List.mem_flatMap.mp h
  unfold possible
  rcases one_mem h with ⟨rfl, f⟩ | ⟨rfl, _, rfl⟩ | ⟨_, rfl | h⟩
  · simp [f]
  · simp
  · simp
  · simp [h]
theorem escaped_free {mode c : BitVec 8} (h : possible mode c = false) (s : Text) : c ∉ escaped s mode := fun m => by
  rw [escaped_mem m] at h; cases h

/-- A byte that needs no escape, and is in none, is in the result if it is in the string. -/
theorem escaped_keeps {mode c : BitVec 8} (h : (!flagged c mode && !digits.contains c) = true) (s : Text) : c ∈ escaped s mode ↔ c ∈ s := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  constructor
  · intro m
    obtain ⟨b, hb, m⟩ := List.mem_flatMap.mp m
    rcases one_mem m with ⟨rfl, _⟩ | ⟨rfl, rfl, rfl⟩ | ⟨_, rfl | m⟩
    · exact hb
    · exact absurd h.1 (by decide)
    · have := h.1
      unfold flagged at this
      rw [show kept[(37 : BitVec 8).toNat]?.getD 0 = 0 from rfl] at this
      simp at this
    · exact absurd m h.2
  · intro m
    refine List.mem_flatMap.mpr ⟨c, m, ?_⟩
    rcases kinds mode c with ⟨_, f, _⟩ | ⟨_, f, _⟩ | ⟨_, _, e, _⟩
    · rw [h.1] at f; cases f
    · rw [h.1] at f; cases f
    · rw [e]; exact List.mem_singleton.mpr rfl
/-- url.QueryEscape writes a plus only for a space. -/
theorem escaped_plus (s : Text) : 43 ∈ escaped s 32 ↔ 32 ∈ s := by
  constructor
  · intro m
    obtain ⟨b, hb, m⟩ := List.mem_flatMap.mp m
    rcases one_mem m with ⟨rfl, f⟩ | ⟨_, rfl, _⟩ | ⟨_, m | m⟩
    · exact absurd f (by decide)
    · exact hb
    · exact absurd m (by decide)
    · exact absurd m (by decide)
  · exact fun m => List.mem_flatMap.mpr ⟨32, m, by decide⟩

theorem escaped_size (s : Text) (mode : BitVec 8) :
    (s.length : Int) ≤ (escaped s mode).length ∧ ((escaped s mode).length : Int) ≤ 3 * (s.length : Int) := by
  have := escaped_length mode s
  have := hexes_le mode s
  omega

/-- `P` says as a number what a byte of a result can be. -/
theorem escaped_at {mode : BitVec 8} {P : Nat → Prop} (all : ∀ n : Nat, n < 256 → possible mode (BitVec.ofNat 8 n) = true → P n) (s : Text) (i : Nat) :
    i < (escaped s mode).length → P (((escaped s mode)[i]?).getD 0).toNat := by
  intro k
  rw [List.getElem?_eq_getElem k, Option.getD_some]
  refine all _ (BitVec.isLt _) ?_
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact escaped_mem (List.getElem_mem k)

/-- `P` says as a number which bytes need no escape. -/
theorem escaped_plain {mode : BitVec 8} {P : Nat → Prop} (all : ∀ n : Nat, n < 256 → P n → flagged (BitVec.ofNat 8 n) mode = false) (s : Text)
    (h : ∀ i, i < s.length → P ((s[i]?).getD 0).toNat) : escaped s mode = s := by
  refine escaped_same mode s fun c m => ?_
  obtain ⟨i, k, e⟩ := List.mem_iff_getElem.mp m
  have := h i k
  rw [List.getElem?_eq_getElem k, Option.getD_some, e] at this
  have := all _ c.isLt this
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-- Say as a number that `want` holds for a byte. -/
def among (want : BitVec 8 → Bool) : MetaM Expr := withLocalDeclD `n (mkConst ``Nat) fun n => do
  let mut parts : Array Expr := #[]
  let mut start := 0
  for i in [0:257] do
    if i < 256 && want (BitVec.ofNat 8 i) then continue
    if start + 1 == i then parts := parts.push (← mkEq n (toExpr start))
    else if start < i then parts := parts.push (mkAnd (← mkAppM ``LE.le #[toExpr start, n]) (← mkAppM ``LE.le #[n, toExpr (i - 1)]))
    start := i + 1
  mkLambdaFVars #[n] (match parts.toList.reverse with | [] => mkConst ``False | last :: rest => rest.foldl (fun p q => mkOr q p) last)

/-- A proof of `p` that only the kernel computes, because the table is long. -/
def decided (p : Expr) : MetaM Expr := do
  let d ← mkDecide p
  unless (← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) d)).isConstOf ``true do throwError "not true"
  return mkApp3 (mkConst ``of_decide_eq_true) p d.appArg! (← mkEqRefl (mkConst ``true))

/-- The mode of a result, if it is known, and its string. -/
def result? (e : Expr) : MetaM (Option (Expr × Expr × Option (BitVec 8))) := do
  unless e.isAppOfArity ``escaped 2 && !e.hasLooseBVars do return none
  let mode := e.appArg!
  let value := (← getBitVecValue? mode).bind fun ⟨w, v⟩ => if w == 8 then some (BitVec.ofNat 8 v.toNat) else none
  return some (e.appFn!.appArg!, mode, value)

/-- The bytes that the goal or what is known looks for in a text. -/
def sought : TacticM (Array (Expr × BitVec 8)) := withMainContext do
  let mut out := #[]
  for e in ← allTerms do
    if e.hasLooseBVars then continue
    let some c := (match e.getAppFnArgs with
      | (``RuleSplit.index, #[_, c]) => some c
      | (``List.count, #[_, _, c, _]) => some c
      | (``Membership.mem, #[_, _, _, _, c]) => some c
      | (``List.cons, #[_, c, _]) => some c
      | _ => none) | continue
    let some ⟨8, v⟩ ← try getBitVecValue? c catch _ => pure none | continue
    unless out.any (·.2 == v) do out := out.push (c, v)
  return out

theorem cut_mem {s t : Text} {a b : Nat} {c : BitVec 8} (h : (s.take b).drop a = c :: t) : c ∈ s :=
  List.mem_of_mem_take (List.mem_of_mem_drop (h ▸ List.mem_cons_self ..))

/-- Add which bytes that are looked for are in the results. -/
def learnSought (results : Array (Expr × Expr × BitVec 8)) : TacticM Unit := do
  let wanted ← sought
  for (s, mode, m) in results do
    for (c, v) in wanted do
      if !possible m v then
        learn do mkAppM ``escaped_free #[← decided (← mkEq (mkApp2 (mkConst ``possible) mode c) (mkConst ``false)), s]
      else if !flagged v m && !digits.contains v then
        learn (return mkApp4 (mkConst ``escaped_keeps) mode c (← mkEqRefl (mkConst ``true)) s)
      else if v == 43 && m == 32 then
        learn (return mkApp (mkConst ``escaped_plus) s)

/-- Add how often the byte `c` is in the text `t`, which joins a result and others. -/
partial def countParts (c : Expr) (v : BitVec 8) (t : Expr) : TacticM Unit := do
  if let (``HAppend.hAppend, #[_, _, _, _, a, b]) := t.getAppFnArgs then
    learn (mkAppOptM ``List.count_append #[none, none, c, a, b])
    countParts c v a
    countParts c v b
  else if let some (_, bytes) := t.listLit? then
    let values ← bytes.filterMapM fun b => return (← getBitVecValue? b).map (·.2.toNat)
    if values.length == bytes.length then learn do
      mkDecideProof (← mkEq (← mkAppM ``List.count #[c, t]) (toExpr (values.count v.toNat)))
  else if let some (s, mode, some m) ← result? t then
    if !possible m v then learn do
      let no ← decided (← mkEq (mkApp2 (mkConst ``possible) mode c) (mkConst ``false))
      mkAppM ``Iff.mpr #[← mkAppOptM ``List.count_eq_zero #[none, none, none, c, t], ← mkAppM ``escaped_free #[no, s]]

/-- Add what is known about each result. -/
elab "escape_facts" : tactic => do
  let mut found := false
  let mut known := #[]
  let all ← allTerms
  for e in all.reverse do
    let some (s, mode, value) ← withMainContext <| result? e | continue
    found := true
    learn (return mkApp2 (mkConst ``escaped_size) s mode)
    let some m := value | continue
    known := known.push (s, mode, m)
    for x in all do
      let (``Option.getD, #[_, get, _]) := x.getAppFnArgs | continue
      let (``GetElem?.getElem?, #[_, _, _, _, _, l, i]) := get.getAppFnArgs | continue
      if l != e || i.hasLooseBVars then continue
      learn do
        let source := mkApp2 (mkConst ``escaped_at) mode (← among (possible m))
        let proof := mkApp3 source (← decided (← Core.betaReduce (← inferType source).bindingDomain!)) s i
        mkExpectedTypeHint proof (← Core.betaReduce (← inferType proof))
  unless found do throwError "no result"
  try learnSought known catch _ => pure ()
  for e in all do
    let (``List.count, #[_, _, c, t]) := e.getAppFnArgs | continue
    if e.hasLooseBVars || (t.find? (·.isConstOf ``escaped)).isNone then continue
    let some ⟨8, v⟩ ← withMainContext <| getBitVecValue? c | continue
    try withMainContext <| countParts c v t catch _ => pure ()

/-- Prove that an int can hold three times the length of a string. -/
macro "escape_fits" : tactic => `(tactic| first
  | omega
  | ((try library_facts)
     (try simp only [List.length_append, List.length_take, List.length_drop, List.length_cons, List.length_nil])
     omega))

/-- Prove something about one byte from what the loops have seen. -/
macro "kept_byte" : tactic => `(tactic| (
  (try simp only [Int.reduceAdd, Int.reduceNeg, BitVec.reduceOfInt, BitVec.reduceToInt] at *)
  (try seen_facts)
  (try simp only [BitVec.le_def, BitVec.lt_def, BitVec.toNat_eq, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat, gt_iff_lt, ge_iff_le, Nat.reducePow, Nat.reduceMod] at *)
  omega))

/-- Prove that no byte of a string needs an escape, so the result is the string. -/
elab "escape_same" : tactic => withMainContext do
  let some (_, a, b) := (← instantiateMVars (← getMainTarget)).eq? | throwError "another goal"
  let (e, turned) := if a.isAppOf ``escaped then (a, false) else (b, true)
  let some (s, mode, some m) ← result? e | throwError "another goal"
  unless (if turned then a else b) == s do throwError "another goal"
  let source := mkApp2 (mkConst ``escaped_plain) mode (← among fun c => !flagged c m)
  let proof := mkApp2 source (← decided (← Core.betaReduce (← inferType source).bindingDomain!)) s
  let goal ← mkFreshExprSyntheticOpaqueMVar (← Core.betaReduce (← inferType proof).bindingDomain!)
  let same := mkApp proof goal
  (← getMainGoal).assign (← if turned then mkEqSymm same else pure same)
  replaceMainGoal [goal.mvarId!]
  evalTactic (← `(tactic| (intro i known; kept_byte)))

/-- Say with `∈` whether a search found something. -/
macro "found_escaped" : tactic => `(tactic| try simp only [RuleSplit.index_self, RuleSplit.index_found, RuleSplit.index_missing, RuleSplit.index_is_missing,
  ge_iff_le, gt_iff_lt, ne_eq, Classical.not_not, Bool.not_eq_true', Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true, Bool.not_eq_false] at *)

/-- Prove that a byte is not in a text. -/
syntax "missing_escaped" : tactic
macro_rules | `(tactic| missing_escaped) => `(tactic| first
  | assumption
  | decide
  | (refine fun found => ?_; have found := List.mem_of_mem_take found; revert found; missing_escaped)
  | (refine fun found => ?_; have found := List.mem_of_mem_drop found; revert found; missing_escaped)
  | (refine fun found => (List.mem_append.mp found).elim ?_ ?_ <;> missing_escaped))

/-- Prove a goal about what is in a result, or that it is the string itself. -/
macro "escape_rule" : tactic => `(tactic| first
  | escape_same
  | (found_escaped
     escape_facts
     first
     | missing_escaped
     | (refine fun cut => ?_; have cut := cut_mem cut; revert cut; missing_escaped)
     | omega
     | (simp_all; done)))

/-! ### Finding the function in a generated model -/

/-- Commands that show that the function `n` in a model is net/url's escape. -/
def links (n : Name) : Command.CommandElabM (Array Syntax) := do
  let #[impl, run, step, next, done, panic, should, asked, written] := idents n
    #["implementation", "run", "step", "Step.next", "Step.done", "Step.panic", "Callee0.implementation", "asks", "written"] | return #[]
  return #[
    ← `(command| theorem $asked (c mode : BitVec 8) : $should c mode = flagged c mode := rfl),
    ← `(command| theorem $written (s : Text) (mode : BitVec 8) (h : (s.length : Int) ≤ 3074457345618258602) (f : Nat) (hf : 3 * s.length + 3 ≤ f) :
        $impl s mode f = $done (escaped s mode) := by
      refine escapes $next $done $panic (should := $should) (run := $run s mode) (fun c => $asked c mode) (by omega) ?_ ?_ ($impl s mode) (fun _ => rfl) f hf
      · intro f s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 t3 t4 t5 t6 t7 h
        have h : $step s mode s0 s1 s2 s3 s4 s5 s6 s7 = _ := h
        rw [$run:ident, h]
      · intro f s0 s1 s2 s3 s4 s5 s6 s7 r h
        have h : $step s mode s0 s1 s2 s3 s4 s5 s6 s7 = _ := h
        rw [$run:ident, h])]

elab "link_escape " n:ident : command => do linkFunction (← links n.getId)

end RuleEscape
