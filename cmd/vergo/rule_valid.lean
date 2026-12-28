import RuleRune

/- What Go's functions for UTF-8 return: utf8.ValidString, utf8.Valid,
   utf8.DecodeLastRuneInString and strings.ToValidUTF8.

   Go reads a string eight bytes at a time where it can, and looks characters up
   in tables. Here the results are defined with `decode`, one character after the
   other. Each function is proved once, for a copy of it as Vergo models it. -/
namespace RuleValid
open Lean Meta Elab Tactic RuleArithmetic RuleText RuleRune

/-- Whether a text starts with a character, and not with a byte that is none. -/
def good (s : Text) : Bool := decide (nth s 0 < 128) || decide (2 ≤ (decode s).2)

def validIn : Nat → Text → Bool
  | 0, _ => true
  | k + 1, s => s.isEmpty || (good s && validIn k (s.drop (decode s).2))

/-- What `utf8.ValidString(s)` returns. -/
def valid (s : Text) : Bool := validIn s.length s

theorem decode_ascii' (s : Text) (h : 0 < s.length) (a : nth s 0 < 128) : decode s = (nth s 0, 1) := by
  rw [decode_nth s h, if_pos a]

theorem size (s : Text) (h : 0 < s.length) : 1 ≤ (decode s).2 ∧ (decode s).2 ≤ 4 ∧ (decode s).2 ≤ s.length :=
  have := decode_size s h; ⟨this.1, this.2.1, this.2.2.1⟩

theorem validIn_enough (k : Nat) (s : Text) (h : s.length ≤ k) : validIn k s = valid s := by
  suffices ∀ (j k : Nat) (s : Text), s.length ≤ j → s.length ≤ k → validIn j s = validIn k s from this k s.length s h (Nat.le_refl _)
  clear h s k
  intro j
  induction j with
  | zero =>
    intro k s hj hk
    have : s = [] := List.length_eq_zero_iff.mp (by omega)
    subst this; cases k <;> rfl
  | succ j ih =>
    intro k s hj hk
    by_cases e : s.length = 0
    · have : s = [] := List.length_eq_zero_iff.mp e
      subst this; cases k <;> rfl
    · obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      have := size s (by omega)
      rw [validIn, validIn, ih k _ (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)]

theorem valid_nil : valid [] = true := rfl
theorem valid_next (s : Text) (h : 0 < s.length) : valid s = (good s && valid (s.drop (decode s).2)) := by
  have := size s h
  rw [valid]
  obtain ⟨k, e⟩ : ∃ k, s.length = k + 1 := ⟨s.length - 1, by omega⟩
  have ne : s.isEmpty = false := by cases s with | nil => simp at h | cons => rfl
  rw [e, validIn, validIn_enough k _ (by rw [List.length_drop]; omega), ne, Bool.false_or]

theorem valid_ascii (s : Text) (h : 0 < s.length) (a : nth s 0 < 128) : valid s = valid (s.drop 1) := by
  rw [valid_next s h, good, decode_ascii' s h a]; simp [a]

/-- A character is what it is whatever comes after it. -/
theorem decode_append (s t : Text) (h : 0 < s.length) (g : good s = true) : decode (s ++ t) = decode s := by
  have e0 : nth (s ++ t) 0 = nth s 0 := by rw [nth_append, if_pos h]
  have e1 : 1 < s.length → nth (s ++ t) 1 = nth s 1 := fun h => by rw [nth_append, if_pos h]
  have e2 : 2 < s.length → nth (s ++ t) 2 = nth s 2 := fun h => by rw [nth_append, if_pos h]
  have e3 : 3 < s.length → nth (s ++ t) 3 = nth s 3 := fun h => by rw [nth_append, if_pos h]
  have p1 := nth_past s 1; have p2 := nth_past s 2; have p3 := nth_past s 3
  simp only [good, Bool.or_eq_true, decide_eq_true_eq] at g
  rw [decode_nth s h] at g ⊢
  rw [decode_nth (s ++ t) (by rw [List.length_append]; omega), e0]
  generalize nth s 0 = a at *
  by_cases c0 : a < 128
  · rw [if_pos c0, if_pos c0]
  rw [if_neg c0] at g ⊢
  rw [if_neg c0]
  by_cases c1 : 194 ≤ a ∧ a < 224 ∧ 128 ≤ nth s 1 ∧ nth s 1 < 192
  · rw [if_pos c1, e1 (by omega), if_pos c1]
  rw [if_neg c1] at g ⊢
  split at g
  · rename_i c2
    rw [if_pos c2, e1 (by omega), e2 (by omega), if_neg c1, if_pos c2]
  rename_i c2
  split at g
  · rename_i c3
    rw [if_neg c2, if_pos c3, e1 (by omega), e2 (by omega), e3 (by omega), if_neg c1, if_neg c2, if_pos c3]
  · simp at g; omega

theorem good_append (s t : Text) (h : 0 < s.length) (g : good s = true) : good (s ++ t) = true := by
  unfold good at g ⊢
  rw [decode_append s t h g, nth_append, if_pos h]; exact g

/-- What comes after a character is not needed to read it. -/
theorem decode_take (s : Text) (h : 0 < s.length) (n : Nat) (hn : (decode s).2 ≤ n) : decode (s.take n) = decode s := by
  have hs := size s h
  have e0 : nth (s.take n) 0 = nth s 0 := nth_take s n 0 (by omega)
  have e1 : 1 < n → nth (s.take n) 1 = nth s 1 := nth_take s n 1
  have e2 : 2 < n → nth (s.take n) 2 = nth s 2 := nth_take s n 2
  have e3 : 3 < n → nth (s.take n) 3 = nth s 3 := nth_take s n 3
  have p1 := nth_past (s.take n) 1; have p2 := nth_past (s.take n) 2; have p3 := nth_past (s.take n) 3
  rw [List.length_take] at p1 p2 p3
  rw [decode_nth (s.take n) (by rw [List.length_take]; omega), e0]
  rw [decode_nth s h] at hn ⊢
  generalize nth s 0 = a at *
  by_cases c0 : a < 128
  · rw [if_pos c0, if_pos c0]
  rw [if_neg c0] at hn ⊢
  rw [if_neg c0]
  by_cases c1 : 194 ≤ a ∧ a < 224 ∧ 128 ≤ nth s 1 ∧ nth s 1 < 192
  · rw [if_pos c1] at hn ⊢; rw [e1 (by omega), if_pos c1]
  rw [if_neg c1] at hn ⊢
  split at hn
  · rename_i c2
    rw [if_pos c2, e1 (by omega), e2 (by omega), if_neg c1, if_pos c2]
  rename_i c2
  split at hn
  · rename_i c3
    rw [if_neg c2, if_pos c3, e1 (by omega), e2 (by omega), e3 (by omega), if_neg c1, if_neg c2, if_pos c3]
  · rename_i c3
    rw [if_neg c2, if_neg c3]
    have q1 : nth (s.take n) 1 = nth s 1 ∨ nth (s.take n) 1 = 0 := by
      by_cases k : 1 < n
      · exact .inl (e1 k)
      · exact .inr (p1 (by omega))
    have q2 : nth (s.take n) 2 = nth s 2 ∨ nth (s.take n) 2 = 0 := by
      by_cases k : 2 < n
      · exact .inl (e2 k)
      · exact .inr (p2 (by omega))
    have q3 : nth (s.take n) 3 = nth s 3 ∨ nth (s.take n) 3 = 0 := by
      by_cases k : 3 < n
      · exact .inl (e3 k)
      · exact .inr (p3 (by omega))
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem valid_append (s t : Text) (h : valid s = true) : valid (s ++ t) = valid t := by
  generalize e : s.length = n
  induction n using Nat.strongRecOn generalizing s with
  | _ n ih =>
    by_cases z : s.length = 0
    · rw [List.length_eq_zero_iff.mp z, List.nil_append]
    have hs := size s (by omega)
    rw [valid_next s (by omega), Bool.and_eq_true] at h
    rw [valid_next (s ++ t) (by rw [List.length_append]; omega), good_append s t (by omega) h.1, decode_append s t (by omega) h.1, Bool.true_and,
      List.drop_append_of_le_length (by omega)]
    exact ih _ (by rw [List.length_drop]; omega) _ h.2 rfl

theorem valid_joined (s t : Text) (h : valid s = true) (k : valid t = true) : valid (s ++ t) = true := by rw [valid_append s t h, k]

/-- ASCII text is valid. -/
theorem valid_plain (s : Text) (h : ∀ i, i < s.length → nth s i < 128) : valid s = true := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [valid_ascii _ (by simp) (h 0 (by simp))]
    refine ih fun i hi => ?_
    have := h (i + 1) (by simpa using hi)
    simpa [nth] using this

/-- One character. -/
def single (c : Text) : Prop := 0 < c.length ∧ good c = true ∧ (decode c).2 = c.length

theorem single_first (s : Text) (h : 0 < s.length) (g : good s = true) : single (s.take (decode s).2) := by
  have := size s h
  refine ⟨by rw [List.length_take]; omega, ?_, by rw [decode_take s h _ (Nat.le_refl _), List.length_take]; omega⟩
  unfold good at g ⊢
  rw [decode_take s h _ (Nat.le_refl _), nth_take _ _ _ (by omega)]; exact g

theorem valid_single (c : Text) (h : single c) : valid c = true := by
  rw [valid_next c h.1, h.2.1, h.2.2, List.drop_length]; rfl

/-- The last character of a valid text. -/
theorem split_last (s : Text) (h : valid s = true) (some : 0 < s.length) : ∃ t c, s = t ++ c ∧ valid t = true ∧ single c := by
  generalize e : s.length = n
  induction n using Nat.strongRecOn generalizing s with
  | _ n ih =>
    have hs := size s some
    rw [valid_next s some, Bool.and_eq_true] at h
    have one := single_first s some h.1
    by_cases z : (s.drop (decode s).2).length = 0
    · refine ⟨[], s, rfl, rfl, some, h.1, ?_⟩
      rw [List.length_drop] at z; omega
    · obtain ⟨t, c, e, ht, hc⟩ := ih _ (by rw [List.length_drop]; omega) _ h.2 (by omega) rfl
      exact ⟨s.take (decode s).2 ++ t, c, by rw [List.append_assoc, ← e, List.take_append_drop], valid_joined _ _ (valid_single _ one) ht, hc⟩

/-- The bytes of a character of more than one byte. -/
theorem single_bytes (c : Text) (h : single c) : (c.length = 1 ∧ nth c 0 < 128) ∨
    (2 ≤ c.length ∧ c.length ≤ 4 ∧ 192 ≤ nth c 0 ∧ ∀ i, 0 < i → i < c.length → 128 ≤ nth c i ∧ nth c i < 192) := by
  obtain ⟨some, g, e⟩ := h
  simp only [good, Bool.or_eq_true, decide_eq_true_eq] at g
  rw [decode_nth c some] at g e
  have three : ∀ i, 0 < i → i < 4 → i = 1 ∨ i = 2 ∨ i = 3 := by omega
  split at e
  · rename_i a; exact .inl ⟨by simp at e; omega, a⟩
  rename_i a; rw [if_neg a] at g
  split at e
  · rename_i b; simp only at e
    exact .inr ⟨by omega, by omega, by omega, fun i p q => by
      have : i = 1 := by omega
      subst this; omega⟩
  rename_i b; rw [if_neg b] at g
  split at e
  · rename_i d; simp only at e
    exact .inr ⟨by omega, by omega, by omega, fun i p q => by
      rcases three i p (by omega) with rfl | rfl | rfl <;> omega⟩
  rename_i d; rw [if_neg d] at g
  split at e
  · rename_i k; simp only at e
    exact .inr ⟨by omega, by omega, by omega, fun i p q => by
      rcases three i p (by omega) with rfl | rfl | rfl <;> omega⟩
  · rename_i k; rw [if_neg k] at g; simp at g; omega

/-! ### The last character -/

/-- Whether a byte can start a character. -/
def starts (b : Nat) : Bool := decide (b < 128 ∨ 192 ≤ b)

/-- Where Go looks for the start of the last character: at most four bytes from the end. -/
def back (s : Text) : Nat :=
  let l := s.length
  if l < 2 then 0 else if starts (nth s (l - 2)) then l - 2
  else if l < 3 then 0 else if starts (nth s (l - 3)) then l - 3
  else if l < 4 then 0 else l - if starts (nth s (l - 4)) then 4 else 5

def last (s : Text) : Int × Int :=
  if s.length = 0 then (65533, 0)
  else if nth s (s.length - 1) < 128 then (nth s (s.length - 1), 1)
  else if back s + (decode (s.drop (back s))).2 = s.length then ((decode (s.drop (back s))).1, (decode (s.drop (back s))).2)
  else (65533, 1)

/-- What `utf8.DecodeLastRuneInString(s)` returns. Vergo's model also gives a
result for texts that are too long for Go. -/
def lastRune (s : Text) : Int × Int :=
  if (s.length : Int) ≤ 9223372036854775807 then last s
  else if nth s (BitVec.ofInt 64 ((s.length : Int) - 1)).toInt.toNat < 128 then (nth s (BitVec.ofInt 64 ((s.length : Int) - 1)).toInt.toNat, 1)
  else (65533, 1)

theorem back_lt (s : Text) (h : 0 < s.length) : back s < s.length := by
  unfold back; dsimp only
  repeat' split
  all_goals omega

theorem last_size (s : Text) : (s.length = 0 → last s = (65533, 0)) ∧ (0 < s.length → 1 ≤ (last s).2 ∧ (last s).2 ≤ 4 ∧ (last s).2 ≤ s.length) ∧
    0 ≤ (last s).1 ∧ (last s).1 ≤ 1114111 := by
  unfold last
  split
  · exact ⟨fun _ => rfl, fun h => by omega, by decide, by decide⟩
  rename_i z
  have b := back_lt s (by omega)
  have d := decode_size (s.drop (back s)) (by rw [List.length_drop]; omega)
  rw [List.length_drop] at d
  refine ⟨fun h => absurd h z, fun _ => ?_, ?_⟩ <;> (repeat' split) <;> simp only [] <;> omega

theorem last_append (t c : Text) (h : single c) : last (t ++ c) = (((decode c).1 : Int), ((decode c).2 : Int)) := by
  have some := h.1
  have len : (t ++ c).length = t.length + c.length := List.length_append ..
  have at_ : ∀ i, i < c.length → nth (t ++ c) (t.length + i) = nth c i := fun i _ => by
    rw [nth_append, if_neg (by omega), Nat.add_sub_cancel_left]
  rw [last, if_neg (by omega)]
  rcases single_bytes c h with ⟨e, a⟩ | ⟨two, four, a, rest⟩
  · have x : nth (t ++ c) ((t ++ c).length - 1) = nth c 0 := by rw [← at_ 0 some]; congr 1; omega
    rw [x, if_pos a, decode_ascii' c some a]; rfl
  · have x : nth (t ++ c) ((t ++ c).length - 1) = nth c (c.length - 1) := by rw [← at_ _ (by omega)]; congr 1; omega
    have y := rest (c.length - 1) (by omega) (by omega)
    have b : back (t ++ c) = t.length := by
      have no : ∀ i, 0 < i → i < c.length → starts (nth (t ++ c) (t.length + i)) = false := fun i p q => by
        rw [at_ i q, starts, decide_eq_false_iff_not]; have := rest i p q; omega
      have yes : starts (nth (t ++ c) (t.length + 0)) = true := by rw [at_ 0 some, starts, decide_eq_true_eq]; omega
      unfold back; dsimp only; rw [len]
      rw [if_neg (by omega)]
      have two' : c.length = 2 ∨ c.length = 3 ∨ c.length = 4 := by omega
      rcases two' with e | e | e
      · rw [e, show t.length + 2 - 2 = t.length + 0 by omega, yes, if_pos rfl]; rfl
      · rw [e, show t.length + 3 - 2 = t.length + 1 by omega, no 1 (by omega) (by omega), if_neg Bool.false_ne_true, if_neg (by omega),
          show t.length + 3 - 3 = t.length + 0 by omega, yes, if_pos rfl]; rfl
      · rw [e, show t.length + 4 - 2 = t.length + 2 by omega, no 2 (by omega) (by omega), if_neg Bool.false_ne_true, if_neg (by omega),
          show t.length + 4 - 3 = t.length + 1 by omega, no 1 (by omega) (by omega), if_neg Bool.false_ne_true, if_neg (by omega),
          show t.length + 4 - 4 = t.length + 0 by omega, yes, if_pos rfl]; rfl
    rw [x, if_neg (by omega), b, List.drop_left, h.2.2, if_pos (by omega)]

theorem lastRune_eq (s : Text) (h : (s.length : Int) ≤ 9223372036854775807) : lastRune s = last s := if_pos h

theorem last_known (s : Text) :
    (0 < s.length → 1 ≤ (lastRune s).2 ∧ (lastRune s).2 ≤ 4 ∧ (lastRune s).2 ≤ s.length) ∧
    (s.length = 0 → (lastRune s).1 = 65533 ∧ (lastRune s).2 = 0) ∧ 0 ≤ (lastRune s).1 ∧ (lastRune s).1 ≤ 1114111 := by
  by_cases h : (s.length : Int) ≤ 9223372036854775807
  · rw [lastRune_eq s h]
    have := last_size s
    exact ⟨this.2.1, fun z => by rw [this.1 z]; exact ⟨rfl, rfl⟩, this.2.2⟩
  · rw [lastRune, if_neg h]
    split <;> exact ⟨fun _ => by dsimp only; omega, fun z => absurd z (by omega), by dsimp only; omega⟩

/-- Text without its last character is still valid. -/
theorem last_shorter (s : Text) (h : (s.length : Int) ≤ 9223372036854775807) (v : valid s = true) (n : Nat) (e : (n : Int) = s.length - (lastRune s).2) :
    valid (s.take n) = true := by
  rw [lastRune_eq s h] at e
  by_cases z : s.length = 0
  · rw [List.length_eq_zero_iff.mp z]; simp [valid_nil]
  · obtain ⟨t, c, rfl, ht, hc⟩ := split_last s v (by omega)
    rw [last_append t c hc, List.length_append, hc.2.2] at e
    dsimp only at e
    rw [show n = t.length by omega, List.take_left]; exact ht

/-- Only text that is not valid ends with a byte that is not a character. -/
theorem last_good (s : Text) (h : (s.length : Int) ≤ 9223372036854775807) (v : valid s = true) (some : 0 < s.length) :
    (lastRune s).1 = 65533 → (lastRune s).2 = 3 := by
  rw [lastRune_eq s h]
  obtain ⟨t, c, rfl, ht, hc⟩ := split_last s v some
  rw [last_append t c hc]
  obtain ⟨some, g, e⟩ := hc
  have l := nth_lt c 0
  have d := decode_nth c some
  simp only [good, Bool.or_eq_true, decide_eq_true_eq] at g
  rw [d] at g ⊢
  clear d e
  (repeat' split) <;> simp_all <;> omega

theorem wrap64 (x : Int) (h : -9223372036854775808 ≤ x ∧ x < 9223372036854775808) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]

/-! ### Go's code for the last character -/
section
variable {S : Type} (next : Int → Int → Int → S) (done : Int → Int → S) (panic : S)
  (start : BitVec 8 → Bool) (rune : Text → (Int × Int → S) → S)

/-- One pass of the loop that looks for the start, as Vergo models it. -/
def goLast (s : Text) (s0 s1 s2 : Int) : S :=
  (if s0 ≥ s2 then (if 0 ≤ s0 ∧ s0 < (s.length : Int) then (if (start ((s[s0.toNat]?).getD 0)) then (if s0 < 0 then (if 0 ≤ 0 ∧ 0 ≤ s1 ∧ s1 ≤
    (s.length : Int) then (rune ((s.take (Int.toNat s1)).drop (Int.toNat 0)) (fun bound0 => (if (BitVec.ofInt 64 (0 + bound0.2)).toInt ≠ s1 then (done
    (65533 : Int) 1) else (done bound0.1 bound0.2)))) else panic) else (if 0 ≤ s0 ∧ s0 ≤ s1 ∧ s1 ≤ (s.length : Int) then (rune ((s.take (Int.toNat
    s1)).drop (Int.toNat s0)) (fun bound1 => (if (BitVec.ofInt 64 (s0 + bound1.2)).toInt ≠ s1 then (done (65533 : Int) 1) else (done bound1.1
    bound1.2)))) else panic)) else (next (BitVec.ofInt 64 (s0 - 1)).toInt s1 s2)) else panic) else (if s0 < 0 then (if 0 ≤ 0 ∧ 0 ≤ s1 ∧ s1 ≤ (s.length
    : Int) then (rune ((s.take (Int.toNat s1)).drop (Int.toNat 0)) (fun bound2 => (if (BitVec.ofInt 64 (0 + bound2.2)).toInt ≠ s1 then (done (65533 :
    Int) 1) else (done bound2.1 bound2.2)))) else panic) else (if 0 ≤ s0 ∧ s0 ≤ s1 ∧ s1 ≤ (s.length : Int) then (rune ((s.take (Int.toNat s1)).drop
    (Int.toNat s0)) (fun bound3 => (if (BitVec.ofInt 64 (s0 + bound3.2)).toInt ≠ s1 then (done (65533 : Int) 1) else (done bound3.1 bound3.2)))) else
    panic)))

/-- What Go does before it. -/
def goLastStart (s : Text) : S :=
  (if (s.length : Int) = 0 then (done (65533 : Int) 0) else (if 0 ≤ (BitVec.ofInt 64 ((s.length : Int) - 1)).toInt ∧ (BitVec.ofInt 64 ((s.length :
    Int) - 1)).toInt < (s.length : Int) then (if (BitVec.ofNat 32 ((s[(BitVec.ofInt 64 ((s.length : Int) - 1)).toInt.toNat]?).getD 0).toNat).toInt <
    (128 : Int) then (done (BitVec.ofNat 32 ((s[(BitVec.ofInt 64 ((s.length : Int) - 1)).toInt.toNat]?).getD 0).toNat).toInt 1) else (next
    (BitVec.ofInt 64 ((BitVec.ofInt 64 ((s.length : Int) - 1)).toInt - 1)).toInt (s.length : Int) (max (BitVec.ofInt 64 ((s.length : Int) - 4)).toInt
    0))) else panic))

variable {s : Text} {run : Nat → Int → Int → Int → S}
  (hs : ∀ b, start b = starts b.toNat) (hr : ∀ s k, rune s k = k (((decode s).1 : Int), ((decode s).2 : Int)))
  (goes : ∀ f s0 s1 s2 t0 t1 t2, goLast next done panic start rune s s0 s1 s2 = next t0 t1 t2 → run (f + 1) s0 s1 s2 = run f t0 t1 t2)
  (ends : ∀ f s0 s1 s2 r0 r1, goLast next done panic start rune s s0 s1 s2 = done r0 r1 → run (f + 1) s0 s1 s2 = done r0 r1)
include hs hr goes ends

omit goes in
/-- The result once the start is known. -/
theorem last_done (s0 : Int) (hi : s0 < s.length) (big : s0 < 9223372036854775808) (s2 : Int) (some : 0 < s.length)
    (stop : s0 < s2 ∨ 0 ≤ s0 ∧ starts (nth s s0.toNat) = true) (zero : 0 ≤ s2) (f : Nat) :
    let d := decode (s.drop s0.toNat)
    run (f + 1) s0 s.length s2 = if (BitVec.ofInt 64 ((s0.toNat : Int) + d.2)).toInt = s.length then done d.1 d.2 else done 65533 1 := by
  intro d
  have fin : ∀ x : S, goLast next done panic start rune s s0 s.length s2 = x → (∃ r0 r1, x = done r0 r1) → run (f + 1) s0 s.length s2 = x :=
    fun x h ⟨r0, r1, e⟩ => by rw [e] at h ⊢; exact ends _ _ _ _ _ _ h
  refine fin _ ?_ (by split <;> exact ⟨_, _, rfl⟩)
  have all : s.take (s.length : Int).toNat = s := by rw [Int.toNat_natCast, List.take_length]
  unfold goLast
  simp only [hr, all, Int.toNat_zero]
  by_cases neg : s0 < 0
  · have z : s0.toNat = 0 := by omega
    rw [if_neg (by omega), if_pos neg, if_pos (by omega)]
    have : d = decode (s.drop 0) := by show decode (s.drop s0.toNat) = _; rw [z]
    rw [z, this, ite_not]; rfl
  · have at_ : start ((s[s0.toNat]?).getD 0) = starts (nth s s0.toNat) := hs _
    have back : ((s0.toNat : Nat) : Int) = s0 := by omega
    rw [back]
    by_cases c : s0 ≥ s2
    · rw [if_pos c, if_pos (by omega), at_, if_pos ((stop.resolve_left (by omega)).2), if_neg neg, if_pos (by omega), ite_not]
    · rw [if_neg c, if_neg neg, if_pos (by omega), ite_not]

omit hr ends in
theorem last_goes (s0 : Int) (hi : s0 < s.length) (big : s0 < 9223372036854775808) (s2 : Int) (h : s2 ≤ s0) (zero : 0 ≤ s2)
    (no : starts (nth s s0.toNat) = false) (f : Nat) : run (f + 1) s0 s.length s2 = run f (s0 - 1) s.length s2 := by
  refine goes _ _ _ _ _ _ _ ?_
  have at_ : start ((s[s0.toNat]?).getD 0) = starts (nth s s0.toNat) := hs _
  unfold goLast
  rw [if_pos h, if_pos (by omega), at_, no, if_neg Bool.false_ne_true, wrap64 _ (by omega)]

/-- Go's utf8.DecodeLastRuneInString returns `lastRune`, and Vergo's model panics
for some texts that are too long for Go. -/
theorem last_run (whole : Nat → S)
    (h1 : ∀ f r0 r1, goLastStart next done panic s = done r0 r1 → whole f = done r0 r1)
    (h2 : ∀ f t0 t1 t2, goLastStart next done panic s = next t0 t1 t2 → whole f = run f t0 t1 t2)
    (h3 : ∀ f, goLastStart next done panic s = panic → whole f = panic)
    (f : Nat) (hf : 5 ≤ f) : whole f =
      if (s.length : Int) = 0 ∨ 0 ≤ (BitVec.ofInt 64 ((s.length : Int) - 1)).toInt then done (lastRune s).1 (lastRune s).2 else panic := by
  by_cases z : (s.length : Int) = 0
  · rw [if_pos (.inl z), lastRune_eq s (by omega), (last_size s).1 (by omega)]
    exact h1 _ _ _ (by rw [goLastStart, if_pos z])
  by_cases p : 0 ≤ (BitVec.ofInt 64 ((s.length : Int) - 1)).toInt
  case neg => rw [if_neg (by omega)]; exact h3 _ (by rw [goLastStart, if_neg z, if_neg (by omega)])
  rw [if_pos (.inr p)]
  have most : (BitVec.ofInt 64 ((s.length : Int) - 1)).toInt ≤ (s.length : Int) - 1 ∧ (BitVec.ofInt 64 ((s.length : Int) - 1)).toInt < 9223372036854775808 ∧
      ((BitVec.ofInt 64 ((s.length : Int) - 4)).toInt = (BitVec.ofInt 64 ((s.length : Int) - 1)).toInt - 3) := by
    simp only [BitVec.toInt_ofInt, Int.bmod_def] at p ⊢; omega
  have ez : (s.length : Int) ≤ 9223372036854775807 → (BitVec.ofInt 64 ((s.length : Int) - 1)).toInt = (s.length : Int) - 1 := fun h => wrap64 _ (by omega)
  have long : ¬ (s.length : Int) ≤ 9223372036854775807 → ∀ x, (BitVec.ofInt 64 x).toInt ≠ s.length := fun h x => by
    have := BitVec.toInt_lt (x := BitVec.ofInt 64 x); omega
  have e : goLastStart next done panic s = if nth s (BitVec.ofInt 64 ((s.length : Int) - 1)).toInt.toNat < 128 then
      done (nth s (BitVec.ofInt 64 ((s.length : Int) - 1)).toInt.toNat) 1 else
      next ((BitVec.ofInt 64 ((s.length : Int) - 1)).toInt - 1) s.length (max ((BitVec.ofInt 64 ((s.length : Int) - 1)).toInt - 3) 0) := by
    rw [goLastStart, if_neg z, if_pos (by omega), word, most.2.2]
    generalize (BitVec.ofInt 64 ((s.length : Int) - 1)).toInt = P at *
    rw [wrap64 (P - 1) (by omega)]
    by_cases q : nth s P.toNat < 128
    · rw [if_pos q, if_pos (by unfold nth at q; omega)]; rfl
    · rw [if_neg q, if_neg (by unfold nth at q; omega)]
  generalize hp : (BitVec.ofInt 64 ((s.length : Int) - 1)).toInt = P at *
  obtain ⟨a, b, -⟩ := most
  by_cases q : nth s P.toNat < 128
  · rw [if_pos q] at e
    rw [h1 _ _ _ e]
    by_cases k : (s.length : Int) ≤ 9223372036854775807
    · have q' : nth s (s.length - 1) < 128 := by rw [show s.length - 1 = P.toNat by have := ez k; omega]; exact q
      rw [lastRune_eq s k, last, if_neg (by omega), if_pos q', show s.length - 1 = P.toNat by have := ez k; omega]
    · rw [lastRune, if_neg k, hp, if_pos q]
  rw [if_neg q] at e
  rw [h2 _ _ _ _ e]
  have done_ := fun s0 h => last_done next done panic start rune hs hr ends (s := s) s0 h
  have goes_ := fun s0 h => last_goes next done panic start rune hs goes (s := s) s0 h
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 4 := ⟨f - 4, by omega⟩
  -- The place that the loop finds.
  have search : ∃ i : Nat, i < s.length ∧ ((s.length : Int) ≤ 9223372036854775807 → i = back s) ∧
      run (f + 4) (P - 1) s.length (max (P - 3) 0) = if (BitVec.ofInt 64 ((i : Int) + (decode (s.drop i)).2)).toInt = s.length then
        done (decode (s.drop i)).1 (decode (s.drop i)).2 else done 65533 1 := by
    have b0 : (s.length : Int) ≤ 9223372036854775807 → (s.length : Int) = P + 1 := fun k => by have := ez k; omega
    by_cases c1 : P - 1 < 0
    · exact ⟨_, by omega, fun k => by have := b0 k; unfold back; rw [if_pos (by omega)]; omega, done_ (P - 1) (by omega) (by omega) _ (by omega) (.inl (by omega)) (by omega) _⟩
    by_cases c2 : starts (nth s (P - 1).toNat) = true
    · exact ⟨_, by omega, fun k => by
        have := b0 k; unfold back; dsimp only
        rw [if_neg (by omega), show s.length - 2 = (P - 1).toNat by omega, if_pos c2], done_ (P - 1) (by omega) (by omega) _ (by omega) (.inr ⟨by omega, c2⟩) (by omega) _⟩
    rw [goes_ (P - 1) (by omega) (by omega) _ (by omega) (by omega) (by simpa using c2) _]
    by_cases c3 : P - 1 - 1 < 0
    · exact ⟨_, by omega, fun k => by
        have := b0 k; unfold back; dsimp only
        rw [if_neg (by omega), show s.length - 2 = (P - 1).toNat by omega, if_neg c2, if_pos (by omega)]; omega,
        done_ (P - 1 - 1) (by omega) (by omega) _ (by omega) (.inl (by omega)) (by omega) _⟩
    by_cases c4 : starts (nth s (P - 1 - 1).toNat) = true
    · exact ⟨_, by omega, fun k => by
        have := b0 k; unfold back; dsimp only
        rw [if_neg (by omega), show s.length - 2 = (P - 1).toNat by omega, if_neg c2, if_neg (by omega), show s.length - 3 = (P - 1 - 1).toNat by omega, if_pos c4],
        done_ (P - 1 - 1) (by omega) (by omega) _ (by omega) (.inr ⟨by omega, c4⟩) (by omega) _⟩
    rw [goes_ (P - 1 - 1) (by omega) (by omega) _ (by omega) (by omega) (by simpa using c4) _]
    by_cases c5 : P - 1 - 1 - 1 < 0
    · exact ⟨_, by omega, fun k => by
        have := b0 k; unfold back; dsimp only
        rw [if_neg (by omega), show s.length - 2 = (P - 1).toNat by omega, if_neg c2, if_neg (by omega), show s.length - 3 = (P - 1 - 1).toNat by omega, if_neg c4, if_pos (by omega)]; omega,
        done_ (P - 1 - 1 - 1) (by omega) (by omega) _ (by omega) (.inl (by omega)) (by omega) _⟩
    by_cases c6 : starts (nth s (P - 1 - 1 - 1).toNat) = true
    · exact ⟨_, by omega, fun k => by
        have := b0 k; unfold back; dsimp only
        rw [if_neg (by omega), show s.length - 2 = (P - 1).toNat by omega, if_neg c2, if_neg (by omega), show s.length - 3 = (P - 1 - 1).toNat by omega, if_neg c4, if_neg (by omega),
          show s.length - 4 = (P - 1 - 1 - 1).toNat by omega, if_pos c6]; omega,
        done_ (P - 1 - 1 - 1) (by omega) (by omega) _ (by omega) (.inr ⟨by omega, c6⟩) (by omega) _⟩
    rw [goes_ (P - 1 - 1 - 1) (by omega) (by omega) _ (by omega) (by omega) (by simpa using c6) _]
    exact ⟨_, by omega, fun k => by
      have := b0 k; unfold back; dsimp only
      rw [if_neg (by omega), show s.length - 2 = (P - 1).toNat by omega, if_neg c2, if_neg (by omega), show s.length - 3 = (P - 1 - 1).toNat by omega, if_neg c4, if_neg (by omega),
        show s.length - 4 = (P - 1 - 1 - 1).toNat by omega, if_neg c6]; omega,
      done_ (P - 1 - 1 - 1 - 1) (by omega) (by omega) _ (by omega) (.inl (by omega)) (by omega) _⟩
  obtain ⟨i, inside, same, r⟩ := search
  rw [r]
  by_cases k : (s.length : Int) ≤ 9223372036854775807
  · have := same k
    subst this
    have q' : ¬ nth s (s.length - 1) < 128 := by rw [show s.length - 1 = P.toNat by have := ez k; omega]; exact q
    have d := size (s.drop (back s)) (by rw [List.length_drop]; omega)
    rw [List.length_drop] at d
    rw [wrap64 ((back s : Int) + (decode (s.drop (back s))).2) (by omega), lastRune_eq s k, last, if_neg (show ¬ s.length = 0 by omega), if_neg q']
    by_cases x : back s + (decode (s.drop (back s))).2 = s.length
    · rw [if_pos (by omega), if_pos x]
    · rw [if_neg (by omega), if_neg x]
  · rw [if_neg (long k _), lastRune, if_neg k, hp, if_neg q]
end

/-! ### Go's code for valid text -/

/-- How long a character is that starts with a byte for two, three or four bytes. -/
theorem size_two (s : Text) (h : 0 < s.length) (a : 194 ≤ nth s 0 ∧ nth s 0 < 224) :
    (decode s).2 = if 128 ≤ nth s 1 ∧ nth s 1 < 192 then 2 else 1 := by
  rw [decode_nth s h, if_neg (by omega)]
  split
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem size_three (s : Text) (h : 0 < s.length) (a : 224 ≤ nth s 0 ∧ nth s 0 < 240) :
    (decode s).2 = if (128 ≤ nth s 1 ∧ nth s 1 < 192) ∧ (128 ≤ nth s 2 ∧ nth s 2 < 192) ∧
      (nth s 0 ≠ 224 ∨ nth s 1 ≥ 160) ∧ (nth s 0 ≠ 237 ∨ nth s 1 < 160) then 3 else 1 := by
  rw [decode_nth s h, if_neg (by omega), if_neg (by omega)]
  split
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega), if_neg (by omega)]
theorem size_four (s : Text) (h : 0 < s.length) (a : 240 ≤ nth s 0 ∧ nth s 0 ≤ 244) :
    (decode s).2 = if (128 ≤ nth s 1 ∧ nth s 1 < 192) ∧ (128 ≤ nth s 2 ∧ nth s 2 < 192) ∧ (128 ≤ nth s 3 ∧ nth s 3 < 192) ∧
      (nth s 0 ≠ 240 ∨ nth s 1 ≥ 144) ∧ (nth s 0 ≠ 244 ∨ nth s 1 < 144) then 4 else 1 := by
  rw [decode_nth s h, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  split
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega)]
theorem size_bad (s : Text) (h : 0 < s.length) (a : 128 ≤ nth s 0 ∧ nth s 0 < 194 ∨ 244 < nth s 0) : (decode s).2 = 1 := by
  rw [decode_nth s h, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem valid_skip (s : Text) (n : Nat) (hn : n ≤ s.length) (h : ∀ i, i < n → nth s i < 128) : valid (s.drop n) = valid s := by
  conv => rhs; rw [← List.take_append_drop n s]
  refine (valid_append _ _ (valid_plain _ fun i hi => ?_)).symm
  rw [List.length_take] at hi
  rw [nth_take _ _ _ (by omega)]; exact h i (by omega)

theorem valid_wide (s : Text) (h : 0 < s.length) (n : Nat) (hn : (decode s).2 = n) (two : 2 ≤ n) : valid (s.drop n) = valid s := by
  rw [valid_next s h, hn, good, hn]; simp [two]
theorem valid_wrong (s : Text) (h : 0 < s.length) (a : 128 ≤ nth s 0) (hn : (decode s).2 = 1) : valid s = false := by
  rw [valid_next s h, good, hn]; simp; omega

/-- Eight bytes with no highest bit are ASCII. -/
def high : BitVec 64 := 9259542123273814144

theorem or_high (a b : BitVec 64) (h : (a ||| b) &&& high = 0) : a &&& high = 0 ∧ b &&& high = 0 := by
  have all : ∀ i, (a.getLsbD i = false ∧ b.getLsbD i = false) ∨ high.getLsbD i = false := fun i => by
    have := congrArg (·.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_zero] at this
    revert this; cases a.getLsbD i <;> cases b.getLsbD i <;> cases high.getLsbD i <;> simp
  constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i _; have := all i; simp only [BitVec.getLsbD_and, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_zero]
                   revert this; cases a.getLsbD i <;> cases b.getLsbD i <;> cases high.getLsbD i <;> simp)

theorem byte_high (b : BitVec 8) (k : Nat) (hk : k < 8) (h : ((b.setWidth 64) <<< (8 * k)) &&& high = 0) : b.toNat < 128 := by
  have one : ∀ k, k < 8 → high.getLsbD (8 * k + 7) = true := by decide
  have one := one k hk
  have := congrArg (·.getLsbD (8 * k + 7)) h
  simp only [BitVec.getLsbD_and, one, Bool.and_true, BitVec.getLsbD_shiftLeft, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_zero, BitVec.getLsbD_setWidth] at this
  rw [show 8 * k + 7 - 8 * k = 7 by omega, decide_eq_true (show 8 * k + 7 < 64 by omega), decide_eq_true (show 7 < 64 by omega),
    decide_eq_false (show ¬ 8 * k + 7 < 8 * k by omega)] at this
  simp only [Bool.not_false, Bool.true_and] at this
  by_cases c : b.toNat < 128
  · exact c
  · exfalso
    have l := b.isLt
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq] at this
    simp at this; omega

/-- The model of Go's `word`, which reads eight bytes as one number. -/
def goWord {O : Type} (done : BitVec 64 → O) (panic : O) (s : Text) : O :=
  (if false then (if 0 ≤ 0 ∧ 0 < (s.length : Int) then (if 0 ≤ 1 ∧ 1 < (s.length : Int) then (if 0 ≤ 2 ∧ 2 < (s.length : Int) then (if 0 ≤ 3 ∧ 3 <
    (s.length : Int) then (done ((((BitVec.ofNat 64 ((s[(Int.toNat 0)]?).getD 0).toNat) ||| (if (8 : Nat) < 64 then (((BitVec.ofNat 64 ((s[(Int.toNat
    1)]?).getD 0).toNat) : BitVec 64) <<< (8 : Nat)) else 0)) ||| (if (16 : Nat) < 64 then (((BitVec.ofNat 64 ((s[(Int.toNat 2)]?).getD 0).toNat) :
    BitVec 64) <<< (16 : Nat)) else 0)) ||| (if (24 : Nat) < 64 then (((BitVec.ofNat 64 ((s[(Int.toNat 3)]?).getD 0).toNat) : BitVec 64) <<< (24 :
    Nat)) else 0))) else panic) else panic) else panic) else panic) else (if 0 ≤ 0 ∧ 0 < (s.length : Int) then (if 0 ≤ 1 ∧ 1 < (s.length : Int) then
    (if 0 ≤ 2 ∧ 2 < (s.length : Int) then (if 0 ≤ 3 ∧ 3 < (s.length : Int) then (if 0 ≤ 4 ∧ 4 < (s.length : Int) then (if 0 ≤ 5 ∧ 5 < (s.length : Int)
    then (if 0 ≤ 6 ∧ 6 < (s.length : Int) then (if 0 ≤ 7 ∧ 7 < (s.length : Int) then (done (BitVec.ofNat 64 ((((((((BitVec.ofNat 64 ((s[(Int.toNat
    0)]?).getD 0).toNat) ||| (if (8 : Nat) < 64 then (((BitVec.ofNat 64 ((s[(Int.toNat 1)]?).getD 0).toNat) : BitVec 64) <<< (8 : Nat)) else 0)) |||
    (if (16 : Nat) < 64 then (((BitVec.ofNat 64 ((s[(Int.toNat 2)]?).getD 0).toNat) : BitVec 64) <<< (16 : Nat)) else 0)) ||| (if (24 : Nat) < 64 then
    (((BitVec.ofNat 64 ((s[(Int.toNat 3)]?).getD 0).toNat) : BitVec 64) <<< (24 : Nat)) else 0)) ||| (if (32 : Nat) < 64 then (((BitVec.ofNat 64
    ((s[(Int.toNat 4)]?).getD 0).toNat) : BitVec 64) <<< (32 : Nat)) else 0)) ||| (if (40 : Nat) < 64 then (((BitVec.ofNat 64 ((s[(Int.toNat
    5)]?).getD 0).toNat) : BitVec 64) <<< (40 : Nat)) else 0)) ||| (if (48 : Nat) < 64 then (((BitVec.ofNat 64 ((s[(Int.toNat 6)]?).getD 0).toNat) :
    BitVec 64) <<< (48 : Nat)) else 0)) ||| (if (56 : Nat) < 64 then (((BitVec.ofNat 64 ((s[(Int.toNat 7)]?).getD 0).toNat) : BitVec 64) <<< (56 :
    Nat)) else 0)).toNat)) else panic) else panic) else panic) else panic) else panic) else panic) else panic) else panic))

theorem word_ascii {O : Type} (done : BitVec 64 → O) (panic : O) (s : Text) (h : 8 ≤ s.length) :
    ∃ w, goWord done panic s = done w ∧ (w &&& high = 0 → ∀ i, i < 8 → nth s i < 128) := by
  unfold goWord
  simp only [if_neg Bool.false_ne_true, show (0 ≤ 0 ∧ (0 : Int) < s.length) = True from by simp; omega,
    show (0 ≤ 1 ∧ (1 : Int) < s.length) = True from by simp; omega, show (0 ≤ 2 ∧ (2 : Int) < s.length) = True from by simp; omega,
    show (0 ≤ 3 ∧ (3 : Int) < s.length) = True from by simp; omega, show (0 ≤ 4 ∧ (4 : Int) < s.length) = True from by simp; omega,
    show (0 ≤ 5 ∧ (5 : Int) < s.length) = True from by simp; omega, show (0 ≤ 6 ∧ (6 : Int) < s.length) = True from by simp; omega,
    show (0 ≤ 7 ∧ (7 : Int) < s.length) = True from by simp; omega, if_true, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    if_pos (show 8 < 64 by decide), if_pos (show 16 < 64 by decide), if_pos (show 24 < 64 by decide), if_pos (show 32 < 64 by decide),
    if_pos (show 40 < 64 by decide), if_pos (show 48 < 64 by decide), if_pos (show 56 < 64 by decide)]
  refine ⟨_, rfl, fun e => ?_⟩
  obtain ⟨e, h7⟩ := or_high _ _ e
  obtain ⟨e, h6⟩ := or_high _ _ e
  obtain ⟨e, h5⟩ := or_high _ _ e
  obtain ⟨e, h4⟩ := or_high _ _ e
  obtain ⟨e, h3⟩ := or_high _ _ e
  obtain ⟨e, h2⟩ := or_high _ _ e
  obtain ⟨h0, h1⟩ := or_high _ _ e
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact byte_high _ 0 (by decide) (by rw [show 8 * 0 = 0 from rfl, BitVec.shiftLeft_zero]; exact h0)
  · exact byte_high _ 1 (by decide) h1
  · exact byte_high _ 2 (by decide) h2
  · exact byte_high _ 3 (by decide) h3
  · exact byte_high _ 4 (by decide) h4
  · exact byte_high _ 5 (by decide) h5
  · exact byte_high _ 6 (by decide) h6
  · exact byte_high _ 7 (by decide) h7

section
variable {S : Type} (next : Bool → Text → S) (done : Bool → S) (panic : S) (word : Text → (BitVec 64 → S) → S) (t0 t1 t2 : List Nat)

/-- One pass of the loop, as Vergo models it. -/
def goValid (b : Bool) (s : Text) : S :=
  (if b then (if (s.length : Int) > 32 then (word s (fun bound0 => (if 0 ≤ 8 ∧ 8 ≤ (s.length : Int) ∧ (s.length : Int) ≤ (s.length : Int) then (word
    ((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 8)) (fun bound1 => (if 0 ≤ 16 ∧ 16 ≤ (s.length : Int) ∧ (s.length : Int) ≤ (s.length : Int)
    then (word ((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 16)) (fun bound2 => (if 0 ≤ 24 ∧ 24 ≤ (s.length : Int) ∧ (s.length : Int) ≤
    (s.length : Int) then (word ((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 24)) (fun bound3 => (if (((bound0 ||| bound1) ||| (bound2 |||
    bound3)) &&& 9259542123273814144) = 0 then (if 0 ≤ 32 ∧ 32 ≤ (s.length : Int) ∧ (s.length : Int) ≤ (s.length : Int) then (next true ((s.take
    (Int.toNat (s.length : Int))).drop (Int.toNat 32))) else panic) else (next false s)))) else panic))) else panic))) else panic))) else (next false
    s)) else (if (s.length : Int) > 0 then (if 0 ≤ 0 ∧ 0 < (s.length : Int) then (if ((s[(Int.toNat 0)]?).getD 0) < 128 then (if 0 ≤ 1 ∧ 1 ≤ (s.length
    : Int) ∧ (s.length : Int) ≤ (s.length : Int) then (if (((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 1)).length : Int) > 8 then (word
    ((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 1)) (fun bound4 => (if (bound4 &&& 9259542123273814144) = 0 then (if 0 ≤ 8 ∧ 8 ≤ (((s.take
    (Int.toNat (s.length : Int))).drop (Int.toNat 1)).length : Int) ∧ (((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 1)).length : Int) ≤
    (((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 1)).length : Int) then (if (((((s.take (Int.toNat (s.length : Int))).drop (Int.toNat
    1)).take (Int.toNat (((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 1)).length : Int))).drop (Int.toNat 8)).length : Int) > 16 then (word
    ((((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 1)).take (Int.toNat (((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 1)).length :
    Int))).drop (Int.toNat 8)) (fun bound5 => (if 0 ≤ 8 ∧ 8 ≤ (((((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 1)).take (Int.toNat (((s.take
    (Int.toNat (s.length : Int))).drop (Int.toNat 1)).length : Int))).drop (Int.toNat 8)).length : Int) ∧ (((((s.take (Int.toNat (s.length :
    Int))).drop (Int.toNat 1)).take (Int.toNat (((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 1)).length : Int))).drop (Int.toNat 8)).length
    : Int) ≤ (((((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 1)).take (Int.toNat (((s.take (Int.toNat (s.length : Int))).drop (Int.toNat
    1)).length : Int))).drop (Int.toNat 8)).length : Int) then (word ((((((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 1)).take (Int.toNat
    (((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 1)).length : Int))).drop (Int.toNat 8)).take (Int.toNat (((((s.take (Int.toNat (s.length :
    Int))).drop (Int.toNat 1)).take (Int.toNat (((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 1)).length : Int))).drop (Int.toNat 8)).length
    : Int))).drop (Int.toNat 8)) (fun bound6 => (if ((bound5 ||| bound6) &&& 9259542123273814144) = 0 then (if 0 ≤ 16 ∧ 16 ≤ (((((s.take (Int.toNat
    (s.length : Int))).drop (Int.toNat 1)).take (Int.toNat (((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 1)).length : Int))).drop (Int.toNat
    8)).length : Int) ∧ (((((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 1)).take (Int.toNat (((s.take (Int.toNat (s.length : Int))).drop
    (Int.toNat 1)).length : Int))).drop (Int.toNat 8)).length : Int) ≤ (((((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 1)).take (Int.toNat
    (((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 1)).length : Int))).drop (Int.toNat 8)).length : Int) then (next true ((((((s.take
    (Int.toNat (s.length : Int))).drop (Int.toNat 1)).take (Int.toNat (((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 1)).length : Int))).drop
    (Int.toNat 8)).take (Int.toNat (((((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 1)).take (Int.toNat (((s.take (Int.toNat (s.length :
    Int))).drop (Int.toNat 1)).length : Int))).drop (Int.toNat 8)).length : Int))).drop (Int.toNat 16))) else panic) else (next false ((((s.take
    (Int.toNat (s.length : Int))).drop (Int.toNat 1)).take (Int.toNat (((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 1)).length : Int))).drop
    (Int.toNat 8)))))) else panic))) else (next false ((((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 1)).take (Int.toNat (((s.take
    (Int.toNat (s.length : Int))).drop (Int.toNat 1)).length : Int))).drop (Int.toNat 8)))) else panic) else (next false ((s.take (Int.toNat (s.length
    : Int))).drop (Int.toNat 1)))))) else (next false ((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 1)))) else panic) else (if (BitVec.ofNat
    64 ((BitVec.ofNat 8 ((t0[((s[(Int.toNat 0)]?).getD 0).toNat]?).getD 0)) &&& 7).toNat).toInt = 2 then (if (s.length : Int) < 2 then (done false)
    else (if 0 ≤ 1 ∧ 1 < (s.length : Int) then (if ((s[(Int.toNat 1)]?).getD 0) < (BitVec.ofNat 8 ((t1[(((BitVec.ofNat 8 ((t0[((s[(Int.toNat
    0)]?).getD 0).toNat]?).getD 0)) : BitVec 8) >>> (4 : Nat)).toNat]?).getD 0)) then (done false) else (if 0 ≤ 1 ∧ 1 < (s.length : Int) then (if
    (BitVec.ofNat 8 ((t2[(((BitVec.ofNat 8 ((t0[((s[(Int.toNat 0)]?).getD 0).toNat]?).getD 0)) : BitVec 8) >>> (4 : Nat)).toNat]?).getD 0)) <
    ((s[(Int.toNat 1)]?).getD 0) then (done false) else (if 0 ≤ 2 ∧ 2 ≤ (s.length : Int) ∧ (s.length : Int) ≤ (s.length : Int) then (next false
    ((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 2))) else panic)) else panic)) else panic)) else (if (BitVec.ofNat 64 ((BitVec.ofNat 8
    ((t0[((s[(Int.toNat 0)]?).getD 0).toNat]?).getD 0)) &&& 7).toNat).toInt = 3 then (if (s.length : Int) < 3 then (done false) else (if 0 ≤ 1 ∧ 1 <
    (s.length : Int) then (if ((s[(Int.toNat 1)]?).getD 0) < (BitVec.ofNat 8 ((t1[(((BitVec.ofNat 8 ((t0[((s[(Int.toNat 0)]?).getD 0).toNat]?).getD
    0)) : BitVec 8) >>> (4 : Nat)).toNat]?).getD 0)) then (done false) else (if 0 ≤ 1 ∧ 1 < (s.length : Int) then (if (BitVec.ofNat 8
    ((t2[(((BitVec.ofNat 8 ((t0[((s[(Int.toNat 0)]?).getD 0).toNat]?).getD 0)) : BitVec 8) >>> (4 : Nat)).toNat]?).getD 0)) < ((s[(Int.toNat
    1)]?).getD 0) then (done false) else (if 0 ≤ 2 ∧ 2 < (s.length : Int) then (if ((s[(Int.toNat 2)]?).getD 0) < 128 then (done false) else (if 0 ≤ 2
    ∧ 2 < (s.length : Int) then (if 191 < ((s[(Int.toNat 2)]?).getD 0) then (done false) else (if 0 ≤ 3 ∧ 3 ≤ (s.length : Int) ∧ (s.length : Int) ≤
    (s.length : Int) then (next false ((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 3))) else panic)) else panic)) else panic)) else panic))
    else panic)) else (if (BitVec.ofNat 64 ((BitVec.ofNat 8 ((t0[((s[(Int.toNat 0)]?).getD 0).toNat]?).getD 0)) &&& 7).toNat).toInt = 4 then (if
    (s.length : Int) < 4 then (done false) else (if 0 ≤ 1 ∧ 1 < (s.length : Int) then (if ((s[(Int.toNat 1)]?).getD 0) < (BitVec.ofNat 8
    ((t1[(((BitVec.ofNat 8 ((t0[((s[(Int.toNat 0)]?).getD 0).toNat]?).getD 0)) : BitVec 8) >>> (4 : Nat)).toNat]?).getD 0)) then (done false) else (if
    0 ≤ 1 ∧ 1 < (s.length : Int) then (if (BitVec.ofNat 8 ((t2[(((BitVec.ofNat 8 ((t0[((s[(Int.toNat 0)]?).getD 0).toNat]?).getD 0)) : BitVec 8) >>>
    (4 : Nat)).toNat]?).getD 0)) < ((s[(Int.toNat 1)]?).getD 0) then (done false) else (if 0 ≤ 2 ∧ 2 < (s.length : Int) then (if ((s[(Int.toNat
    2)]?).getD 0) < 128 then (done false) else (if 0 ≤ 2 ∧ 2 < (s.length : Int) then (if 191 < ((s[(Int.toNat 2)]?).getD 0) then (done false) else (if
    0 ≤ 3 ∧ 3 < (s.length : Int) then (if ((s[(Int.toNat 3)]?).getD 0) < 128 then (done false) else (if 0 ≤ 3 ∧ 3 < (s.length : Int) then (if 191 <
    ((s[(Int.toNat 3)]?).getD 0) then (done false) else (if 0 ≤ 4 ∧ 4 ≤ (s.length : Int) ∧ (s.length : Int) ≤ (s.length : Int) then (next false
    ((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 4))) else panic)) else panic)) else panic)) else panic)) else panic)) else panic)) else
    panic)) else (done false))))) else panic) else (done true)))

/-- What a pass that starts with `s` may do. -/
def Pass (b : Bool) (s : Text) (x : S) : Prop :=
  (∃ b' n, x = next b' (s.drop n) ∧ valid (s.drop n) = valid s ∧ (0 < n ∧ n ≤ s.length ∨ n = 0 ∧ b = true ∧ b' = false)) ∨ x = done (valid s)

variable (hw : ∀ s, 8 ≤ s.length → ∃ w, (∀ k, word s k = k w) ∧ (w &&& high = 0 → ∀ i, i < 8 → nth s i < 128))
  (h0 : ∀ a : BitVec 8, (t0[a.toNat]?).getD 0 = first a.toNat)
  (h1 : t1.take 5 = [128, 160, 128, 144, 128]) (h2 : t2.take 5 = [191, 191, 159, 191, 143])
include hw h0 h1 h2

set_option maxHeartbeats 1000000 in
theorem valid_pass (b : Bool) (s : Text) : Pass next done b s (goValid next done panic word t0 t1 t2 b s) := by
  have eight := fun n (h : 8 ≤ (s.drop n).length) => hw (s.drop n) h
  simp only [List.length_drop, nth_drop] at eight
  have skip : ∀ b' n, 0 < n → n ≤ s.length → (∀ i, i < n → nth s i < 128) → Pass next done b s (next b' (s.drop n)) := fun b' n p q h =>
    .inl ⟨b', n, rfl, valid_skip s n q h, .inl ⟨p, q⟩⟩
  have cut : ∀ n, (s.drop n).take (s.length - n) = s.drop n := fun n => by rw [← List.length_drop, List.take_length]
  unfold goValid
  simp only [cut, Int.toNat_natCast, List.take_length, List.drop_drop, List.length_drop, show Int.toNat 0 = 0 from rfl, show Int.toNat 1 = 1 from rfl,
    show Int.toNat 2 = 2 from rfl, show Int.toNat 3 = 3 from rfl, show Int.toNat 4 = 4 from rfl, show Int.toNat 8 = 8 from rfl,
    show Int.toNat 16 = 16 from rfl, show Int.toNat 24 = 24 from rfl, show Int.toNat 32 = 32 from rfl, Nat.reduceAdd, h0]
  have done_ : s.length = 0 → Pass next done b s (done true) := fun z => by
    rw [List.length_eq_zero_iff.mp z]; exact .inr rfl
  cases b with
  | true =>
    rw [if_pos rfl]
    have stay : Pass next done true s (next false s) := .inl ⟨false, 0, by rw [List.drop_zero], by rw [List.drop_zero], .inr ⟨rfl, rfl, rfl⟩⟩
    by_cases c : (s.length : Int) > 32
    · obtain ⟨w0, e0, a0⟩ := eight 0 (by omega)
      obtain ⟨w1, e1, a1⟩ := eight 8 (by omega)
      obtain ⟨w2, e2, a2⟩ := eight 16 (by omega)
      obtain ⟨w3, e3, a3⟩ := eight 24 (by omega)
      rw [List.drop_zero] at e0
      simp only [if_pos c, e0, e1, e2, e3]
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      by_cases z : (((w0 ||| w1) ||| (w2 ||| w3)) &&& 9259542123273814144) = 0
      · rw [if_pos z, if_pos (by omega)]
        obtain ⟨x, y⟩ := or_high _ _ z
        obtain ⟨x0, x1⟩ := or_high _ _ x
        obtain ⟨x2, x3⟩ := or_high _ _ y
        refine skip _ _ (by omega) (by omega) fun i hi => ?_
        by_cases i0 : i < 8
        · simpa using a0 x0 i i0
        by_cases i1 : i < 16
        · have := a1 x1 (i - 8) (by omega); rwa [show 8 + (i - 8) = i by omega] at this
        by_cases i2 : i < 24
        · have := a2 x2 (i - 16) (by omega); rwa [show 16 + (i - 16) = i by omega] at this
        · have := a3 x3 (i - 24) (by omega); rwa [show 24 + (i - 24) = i by omega] at this
      · rw [if_neg z]; exact stay
    · rw [if_neg c]; exact stay
  | false =>
    rw [if_neg Bool.false_ne_true]
    by_cases some : 0 < s.length
    case neg => rw [if_neg (by omega)]; exact done_ (by omega)
    rw [if_pos (by omega), if_pos (by omega)]
    have at0 : ((s[0]?).getD 0).toNat = nth s 0 := rfl
    have at1 : ((s[1]?).getD 0).toNat = nth s 1 := rfl
    have at2 : ((s[2]?).getD 0).toNat = nth s 2 := rfl
    have at3 : ((s[3]?).getD 0).toNat = nth s 3 := rfl
    by_cases ascii : nth s 0 < 128
    · rw [if_pos (show (s[0]?).getD 0 < 128 from ascii), if_pos (by omega)]
      have one : Pass next done false s (next false (s.drop 1)) := skip _ _ (by omega) (by omega) fun i hi => by rwa [show i = 0 by omega]
      by_cases c : (((s.length - 1 : Nat) : Int)) > 8
      case neg => rw [if_neg c]; exact one
      obtain ⟨w4, e4, a4⟩ := eight 1 (by omega)
      rw [if_pos c, e4]
      by_cases z : (w4 &&& 9259542123273814144) = 0
      case neg => rw [if_neg z]; exact one
      have nine : ∀ i, i < 9 → nth s i < 128 := fun i hi => by
        by_cases i0 : i < 1
        · rwa [show i = 0 by omega]
        · have := a4 z (i - 1) (by omega); rwa [show 1 + (i - 1) = i by omega] at this
      rw [if_pos z, if_pos (by omega)]
      by_cases c : (((s.length - 9 : Nat) : Int)) > 16
      case neg => rw [if_neg c]; exact skip _ _ (by omega) (by omega) nine
      obtain ⟨w5, e5, a5⟩ := eight 9 (by omega)
      obtain ⟨w6, e6, a6⟩ := eight 17 (by omega)
      rw [if_pos c, e5, if_pos (by omega), e6]
      by_cases z : ((w5 ||| w6) &&& 9259542123273814144) = 0
      case neg => rw [if_neg z]; exact skip _ _ (by omega) (by omega) nine
      rw [if_pos z, if_pos (by omega)]
      obtain ⟨x5, x6⟩ := or_high _ _ z
      refine skip _ _ (by omega) (by omega) fun i hi => ?_
      by_cases i0 : i < 9
      · exact nine i i0
      by_cases i1 : i < 17
      · have := a5 x5 (i - 9) (by omega); rwa [show 9 + (i - 9) = i by omega] at this
      · have := a6 x6 (i - 17) (by omega); rwa [show 17 + (i - 17) = i by omega] at this
    rw [if_neg (show ¬ (s[0]?).getD 0 < 128 from ascii)]
    have wide : ∀ n, (decode s).2 = n → 2 ≤ n → Pass next done false s (next false (s.drop n)) := fun n hn two => by
      have := size s some
      exact .inl ⟨false, n, rfl, valid_wide s some n hn two, .inl ⟨by omega, by omega⟩⟩
    have wrong : (decode s).2 = 1 → Pass next done false s (done false) := fun hn => .inr (by rw [valid_wrong s some (by omega) hn])
    have p1 := nth_past s 1; have p2 := nth_past s 2; have p3 := nth_past s 3
    have low : ∀ (v i lo : Nat), i < 5 → (([128, 160, 128, 144, 128] : List Nat)[i]?).getD 0 = lo → ((BitVec.ofNat 8 v : BitVec 8) >>> (4 : Nat)).toNat = i →
        (BitVec.ofNat 8 ((t1[((BitVec.ofNat 8 v : BitVec 8) >>> (4 : Nat)).toNat]?).getD 0)).toNat = lo % 256 := fun v i lo hi hl hv => by
      rw [hv, entry t1 _ 5 i h1 hi, hl, BitVec.toNat_ofNat]
    have top : ∀ (v i lo : Nat), i < 5 → (([191, 191, 159, 191, 143] : List Nat)[i]?).getD 0 = lo → ((BitVec.ofNat 8 v : BitVec 8) >>> (4 : Nat)).toNat = i →
        (BitVec.ofNat 8 ((t2[((BitVec.ofNat 8 v : BitVec 8) >>> (4 : Nat)).toNat]?).getD 0)).toNat = lo % 256 := fun v i lo hi hl hv => by
      rw [hv, entry t2 _ 5 i h2 hi, hl, BitVec.toNat_ofNat]
    have k1 : (128 : BitVec 8).toNat = 128 := rfl
    have k2 : (191 : BitVec 8).toNat = 191 := rfl
    simp only [at0]
    rcases first_cases (nth s 0) (nth_lt s 0) with ⟨ha, h⟩ | ⟨ha, h⟩ | h
    · omega
    · simp only [h]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      exact wrong (size_bad s some ha)
    · rcases h with ⟨ha, h⟩ | ⟨ha, h⟩ | ⟨ha, h⟩ | ⟨ha, h⟩ | ⟨ha, h⟩ | ⟨ha, h⟩ | ⟨ha, h⟩ <;> simp only [h, BitVec.lt_def, at1, at2, at3, k1, k2]
      · rw [if_pos (by decide), low 2 0 128 (by decide) rfl (by decide), top 2 0 191 (by decide) rfl (by decide)]
        (have e := size_two s some (by omega); clear low top eight skip h0 h1 h2 hw cut done_ h k1 k2 at0 at1 at2 at3 ascii; (repeat' refine of_ite (Pass next done false s) (fun _ => ?_) (fun _ => ?_)) <;> first | (exfalso; clear e; omega) | exact wrong (e.trans (if_neg (by clear e; omega))) | exact wide _ (e.trans (if_pos (by omega))) (by decide))
      · rw [if_neg (by decide), if_pos (by decide), low 19 1 160 (by decide) rfl (by decide), top 19 1 191 (by decide) rfl (by decide)]
        (have e := size_three s some (by omega); clear low top eight skip h0 h1 h2 hw cut done_ h k1 k2 at0 at1 at2 at3 ascii; (repeat' refine of_ite (Pass next done false s) (fun _ => ?_) (fun _ => ?_)) <;> first | (exfalso; clear e; omega) | exact wrong (e.trans (if_neg (by clear e; omega))) | exact wide _ (e.trans (if_pos (by omega))) (by decide))
      · rw [if_neg (by decide), if_pos (by decide), low 3 0 128 (by decide) rfl (by decide), top 3 0 191 (by decide) rfl (by decide)]
        (have e := size_three s some (by omega); clear low top eight skip h0 h1 h2 hw cut done_ h k1 k2 at0 at1 at2 at3 ascii; (repeat' refine of_ite (Pass next done false s) (fun _ => ?_) (fun _ => ?_)) <;> first | (exfalso; clear e; omega) | exact wrong (e.trans (if_neg (by clear e; omega))) | exact wide _ (e.trans (if_pos (by omega))) (by decide))
      · rw [if_neg (by decide), if_pos (by decide), low 35 2 128 (by decide) rfl (by decide), top 35 2 159 (by decide) rfl (by decide)]
        (have e := size_three s some (by omega); clear low top eight skip h0 h1 h2 hw cut done_ h k1 k2 at0 at1 at2 at3 ascii; (repeat' refine of_ite (Pass next done false s) (fun _ => ?_) (fun _ => ?_)) <;> first | (exfalso; clear e; omega) | exact wrong (e.trans (if_neg (by clear e; omega))) | exact wide _ (e.trans (if_pos (by omega))) (by decide))
      · rw [if_neg (by decide), if_neg (by decide), if_pos (by decide), low 52 3 144 (by decide) rfl (by decide), top 52 3 191 (by decide) rfl (by decide)]
        (have e := size_four s some (by omega); clear low top eight skip h0 h1 h2 hw cut done_ h k1 k2 at0 at1 at2 at3 ascii; (repeat' refine of_ite (Pass next done false s) (fun _ => ?_) (fun _ => ?_)) <;> first | (exfalso; clear e; omega) | exact wrong (e.trans (if_neg (by clear e; omega))) | exact wide _ (e.trans (if_pos (by omega))) (by decide))
      · rw [if_neg (by decide), if_neg (by decide), if_pos (by decide), low 4 0 128 (by decide) rfl (by decide), top 4 0 191 (by decide) rfl (by decide)]
        (have e := size_four s some (by omega); clear low top eight skip h0 h1 h2 hw cut done_ h k1 k2 at0 at1 at2 at3 ascii; (repeat' refine of_ite (Pass next done false s) (fun _ => ?_) (fun _ => ?_)) <;> first | (exfalso; clear e; omega) | exact wrong (e.trans (if_neg (by clear e; omega))) | exact wide _ (e.trans (if_pos (by omega))) (by decide))
      · rw [if_neg (by decide), if_neg (by decide), if_pos (by decide), low 68 4 128 (by decide) rfl (by decide), top 68 4 143 (by decide) rfl (by decide)]
        (have e := size_four s some (by omega); clear low top eight skip h0 h1 h2 hw cut done_ h k1 k2 at0 at1 at2 at3 ascii; (repeat' refine of_ite (Pass next done false s) (fun _ => ?_) (fun _ => ?_)) <;> first | (exfalso; clear e; omega) | exact wrong (e.trans (if_neg (by clear e; omega))) | exact wide _ (e.trans (if_pos (by omega))) (by decide))

/-- Go's utf8.ValidString returns `valid`. -/
theorem valid_run {run : Nat → Bool → Text → S}
    (goes : ∀ f b s b' s', goValid next done panic word t0 t1 t2 b s = next b' s' → run (f + 1) b s = run f b' s')
    (ends : ∀ f b s r, goValid next done panic word t0 t1 t2 b s = done r → run (f + 1) b s = done r)
    (b : Bool) (s : Text) (f : Nat) (hf : 2 * s.length + 2 ≤ f) : run f b s = done (valid s) := by
  suffices ∀ (m : Nat) (b : Bool) (s : Text) (f : Nat), 2 * s.length + (if b then 1 else 0) ≤ m → m < f → run f b s = done (valid s) from
    this (2 * s.length + 1) b s f (by split <;> omega) (by omega)
  clear hf f s b
  intro m
  induction m with
  | zero =>
    intro b s f hm hf
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rcases valid_pass next done panic word t0 t1 t2 hw h0 h1 h2 b s with ⟨b', n, e, v, d⟩ | e
    · exfalso
      rcases d with d | ⟨_, rfl, _⟩
      · omega
      · simp at hm
    · exact ends _ _ _ _ e
  | succ m ih =>
    intro b s f hm hf
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rcases valid_pass next done panic word t0 t1 t2 hw h0 h1 h2 b s with ⟨b', n, e, v, d⟩ | e
    · rw [goes _ _ _ _ _ e, ← v]
      refine ih b' _ f ?_ (by omega)
      rw [List.length_drop]
      rcases d with d | ⟨rfl, rfl, rfl⟩
      · split at hm <;> split <;> omega
      · simp at hm ⊢; omega
    · exact ends _ _ _ _ e
end

/-! ### Replacing what is not valid -/

def fixIn (r : Text) : Nat → Bool → Text → Text
  | 0, _, _ => []
  | k + 1, bad, s => if s.isEmpty then [] else if good s then s.take (decode s).2 ++ fixIn r k false (s.drop (decode s).2)
      else (if bad then [] else r) ++ fixIn r k true (s.drop 1)

/-- `s` with `r` for each run of bytes that are not part of a character. After
such a byte, `bad` is true. -/
def fix (r : Text) (bad : Bool) (s : Text) : Text := fixIn r s.length bad s

/-- What `strings.ToValidUTF8(s, r)` returns. -/
def toValid (s r : Text) : Text := fix r false s

/-- Go adds the lengths and panics if an int cannot hold the sum. -/
def Fits (s r : Text) : Prop := (s.length : Int) + r.length ≤ 9223372036854775807

theorem fixIn_enough (r : Text) (k : Nat) (b : Bool) (s : Text) (h : s.length ≤ k) : fixIn r k b s = fix r b s := by
  suffices ∀ (j k : Nat) (b : Bool) (s : Text), s.length ≤ j → s.length ≤ k → fixIn r j b s = fixIn r k b s from this k s.length b s h (Nat.le_refl _)
  clear h s k b
  intro j
  induction j with
  | zero =>
    intro k b s hj hk
    have : s = [] := List.length_eq_zero_iff.mp (by omega)
    subst this; cases k <;> rfl
  | succ j ih =>
    intro k b s hj hk
    by_cases e : s.length = 0
    · have : s = [] := List.length_eq_zero_iff.mp e
      subst this; cases k <;> rfl
    · obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      have := size s (by omega)
      rw [fixIn, fixIn, ih k _ _ (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega), ih k _ _ (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)]

theorem fix_nil (r : Text) (b : Bool) : fix r b [] = [] := rfl
theorem fix_next (r : Text) (b : Bool) (s : Text) (h : 0 < s.length) : fix r b s =
    if good s then s.take (decode s).2 ++ fix r false (s.drop (decode s).2) else (if b then [] else r) ++ fix r true (s.drop 1) := by
  have := size s h
  rw [fix]
  obtain ⟨k, e⟩ : ∃ k, s.length = k + 1 := ⟨s.length - 1, by omega⟩
  have ne : s.isEmpty = false := by cases s with | nil => simp at h | cons => rfl
  rw [e, fixIn, fixIn_enough r k _ _ (by rw [List.length_drop]; omega), fixIn_enough r k _ _ (by rw [List.length_drop]; omega), ne, if_neg Bool.false_ne_true]

theorem fix_valid (r : Text) (h : valid r = true) (b : Bool) (s : Text) : valid (fix r b s) = true := by
  generalize e : s.length = n
  induction n using Nat.strongRecOn generalizing s b with
  | _ n ih =>
    by_cases z : s.length = 0
    · rw [List.length_eq_zero_iff.mp z]; rfl
    have hs := size s (by omega)
    rw [fix_next r b s (by omega)]
    split
    · rename_i g
      exact valid_joined _ _ (valid_single _ (single_first s (by omega) g)) (ih _ (by rw [List.length_drop]; omega) _ _ rfl)
    · refine valid_joined _ _ ?_ (ih _ (by rw [List.length_drop]; omega) _ _ rfl)
      cases b
      · exact h
      · rfl
theorem toValid_valid (s r : Text) (h : valid r = true) : valid (toValid s r) = true := fix_valid r h false s

/-- Valid text stays as it is. -/
theorem fix_same (r : Text) (b : Bool) (s : Text) (h : valid s = true) : fix r b s = s := by
  generalize e : s.length = n
  induction n using Nat.strongRecOn generalizing s b with
  | _ n ih =>
    by_cases z : s.length = 0
    · rw [List.length_eq_zero_iff.mp z]; rfl
    have hs := size s (by omega)
    rw [valid_next s (by omega), Bool.and_eq_true] at h
    rw [fix_next r b s (by omega), if_pos h.1, ih _ (by rw [List.length_drop]; omega) _ _ h.2 rfl, List.take_append_drop]
theorem toValid_same (s r : Text) (h : valid s = true) : toValid s r = s := fix_same r false s h
theorem toValid_nil (r : Text) : toValid [] r = [] := rfl

theorem fix_size (r : Text) (k : Nat) (one : 1 ≤ k) (h : r.length ≤ k) (b : Bool) (s : Text) : (fix r b s).length ≤ k * s.length := by
  generalize e : s.length = n
  induction n using Nat.strongRecOn generalizing s b with
  | _ n ih =>
    by_cases z : s.length = 0
    · rw [List.length_eq_zero_iff.mp z]; exact Nat.zero_le _
    have hs := size s (by omega)
    have rest : ∀ i, i ≤ n → 1 ≤ i → k * (n - i) + i ≤ k * n ∧ k * (n - 1) + k = k * n := fun i a p => by
      have x : k * n = k * (n - i) + k * i := by rw [← Nat.mul_add]; congr 1; omega
      have y : k * n = k * (n - 1) + k := by rw [← Nat.mul_succ]; congr 1; omega
      have w : 1 * i ≤ k * i := Nat.mul_le_mul_right i one
      omega
    rw [fix_next r b s (by omega)]
    split
    · have := ih _ (by rw [List.length_drop]; omega) false (s.drop (decode s).2) rfl
      rw [List.length_drop, e] at this
      rw [List.length_append, List.length_take]; have := rest (decode s).2 (by omega) (by omega); omega
    · have := ih _ (by rw [List.length_drop]; omega) true (s.drop 1) rfl
      rw [List.length_drop, e] at this
      have := rest 1 (by omega) (by omega)
      rw [List.length_append]
      cases b
      · show r.length + _ ≤ _; omega
      · show 0 + _ ≤ _; omega
theorem toValid_size (s r : Text) (k : Nat) (one : 1 ≤ k) (h : r.length ≤ k) : (toValid s r).length ≤ k * s.length := fix_size r k one h false s

theorem bad_size (s : Text) (h : 0 < s.length) : good s = false → (decode s).2 = 1 := by
  have := size s h
  simp only [good, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
theorem good_other (s : Text) (h : 0 < s.length) (e : (decode s).1 ≠ 65533) : good s = true := by
  rw [decode_nth s h] at e
  unfold good; rw [decode_nth s h]
  by_cases a : nth s 0 < 128
  · simp [a]
  simp only [a, if_false, decide_false, Bool.false_or, decide_eq_true_eq] at e ⊢
  (repeat' split) <;> simp_all

theorem or_nonzero (x y : Int) (h : 0 < x) (k : x ≤ 9223372036854775807) :
    (BitVec.ofInt 64 ((BitVec.ofInt 64 0) ||| (BitVec.ofInt 64 x)).toInt ||| (BitVec.ofInt 64 y)).toInt ≠ 0 := by
  intro e
  have e := BitVec.eq_of_toInt_eq (y := 0#64) (e.trans rfl)
  rw [BitVec.ofInt_toInt, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.zero_or] at e
  have := congrArg BitVec.toInt (BitVec.or_eq_zero_iff.mp e).1
  rw [wrap64 x (by omega)] at this
  exact absurd (this.trans rfl : x = 0) (by omega)

/-! ### Go's code for it -/
section
variable {S : Type} (next : Bool → Text → Bool → Int → Text → S) (done : Text → S) (panic : S) (rune : Text → (Int × Int → S) → S)

/-- One pass of the loops, as Vergo models them. -/
def goFix (s r : Text) (s0 : Bool) (s1 : Text) (s2 : Bool) (s3 : Int) (s4 : Text) : S :=
  (if s0 then (if s3 < (s4.length : Int) then (if 0 ≤ s3 ∧ s3 < (s4.length : Int) then (if ((s4[s3.toNat]?).getD 0) < 128 then (next true (s1 ++
    ([((s4[s3.toNat]?).getD 0)] : List (BitVec 8))) false (BitVec.ofInt 64 (1 + s3)).toInt s4) else (if 0 ≤ s3 ∧ s3 ≤ (s4.length : Int) ∧ (s4.length :
    Int) ≤ (s4.length : Int) then (rune ((s4.take (Int.toNat (s4.length : Int))).drop (Int.toNat s3)) (fun bound0 => (if bound0.2 = 1 then (if s2 then
    (next true s1 s2 (BitVec.ofInt 64 (1 + s3)).toInt s4) else (next true (s1 ++ r) true (BitVec.ofInt 64 (1 + s3)).toInt s4)) else (if 0 ≤ s3 ∧ s3 ≤
    (BitVec.ofInt 64 (s3 + bound0.2)).toInt ∧ (BitVec.ofInt 64 (s3 + bound0.2)).toInt ≤ (s4.length : Int) then (next true (s1 ++ ((s4.take (Int.toNat
    (BitVec.ofInt 64 (s3 + bound0.2)).toInt)).drop (Int.toNat s3))) false (BitVec.ofInt 64 (s3 + bound0.2)).toInt s4) else panic)))) else panic)) else
    panic) else (done s1)) else (if s3 < (s.length : Int) then (if (runeAt s s3) ≠ (65533 : Int) then (next false ([] : List (BitVec 8)) false
    (nextOffset s s3) ([] : List (BitVec 8))) else (if 0 ≤ s3 ∧ s3 ≤ (s.length : Int) ∧ (s.length : Int) ≤ (s.length : Int) then (rune ((s.take
    (Int.toNat (s.length : Int))).drop (Int.toNat s3)) (fun bound1 => (if bound1.2 = 1 then (if (BitVec.ofInt 64 ((s.length : Int) + (r.length :
    Int))).toInt < 0 then panic else (if 0 ≤ 0 ∧ 0 ≤ s3 ∧ s3 ≤ (s.length : Int) then (if 0 ≤ s3 ∧ s3 ≤ (s.length : Int) ∧ (s.length : Int) ≤ (s.length
    : Int) then (if ((BitVec.ofInt 64 ((BitVec.ofInt 64 0) ||| (BitVec.ofInt 64 (BitVec.ofInt 64 ((s.length : Int) + (r.length : Int))).toInt)).toInt)
    ||| (BitVec.ofInt 64 ((([] : List (BitVec 8)) ++ ((s.take (Int.toNat s3)).drop (Int.toNat 0))).length : Int))).toInt = 0 then (done ((s.take
    (Int.toNat (s.length : Int))).drop (Int.toNat s3))) else (next true (([] : List (BitVec 8)) ++ ((s.take (Int.toNat s3)).drop (Int.toNat 0))) false
    0 ((s.take (Int.toNat (s.length : Int))).drop (Int.toNat s3)))) else panic) else panic)) else (next false ([] : List (BitVec 8)) false (nextOffset
    s s3) ([] : List (BitVec 8)))))) else panic)) else (if ((BitVec.ofInt 64 0) ||| (BitVec.ofInt 64 (([] : List (BitVec 8)).length : Int))).toInt = 0
    then (done s) else (next true ([] : List (BitVec 8)) false 0 s))))

variable {s r : Text} {run : Nat → Bool → Text → Bool → Int → Text → S}
  (hr : ∀ s k, rune s k = k (((decode s).1 : Int), ((decode s).2 : Int)))
  (goes : ∀ f s0 s1 s2 s3 s4 t0 t1 t2 t3 t4, goFix next done panic rune s r s0 s1 s2 s3 s4 = next t0 t1 t2 t3 t4 →
    run (f + 1) s0 s1 s2 s3 s4 = run f t0 t1 t2 t3 t4)
  (ends : ∀ f s0 s1 s2 s3 s4 x, goFix next done panic rune s r s0 s1 s2 s3 s4 = done x → run (f + 1) s0 s1 s2 s3 s4 = done x)
include hr goes ends

/-- The loop that writes the result. -/
theorem fix_write (t : Text) (short : (t.length : Int) ≤ 9223372036854775807) (k i : Nat) (h : i + k = t.length) (out : Text) (b : Bool) (f : Nat) (hf : k < f) :
    run f true out b i t = done (out ++ fix r b (t.drop i)) := by
  induction k using Nat.strongRecOn generalizing i out b f with
  | _ k ih =>
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    by_cases z : k = 0
    · refine ends _ _ _ _ _ _ _ ?_
      rw [goFix, if_pos rfl, if_neg (by omega), List.drop_eq_nil_of_le (by omega), fix_nil, List.append_nil]
    have some : 0 < (t.drop i).length := by rw [List.length_drop]; omega
    have hs := size _ some
    have go : ∀ (n : Nat) (text : Text) (b' : Bool), 1 ≤ n → i + n ≤ t.length → goFix next done panic rune s r true out b i t = next true text b' ((i + n : Nat) : Int) t →
        text ++ fix r b' ((t.drop i).drop n) = out ++ fix r b (t.drop i) → run (f + 1) true out b i t = done (out ++ fix r b (t.drop i)) := fun n text b' p q e same => by
      rw [goes _ _ _ _ _ _ _ _ _ _ _ e, ih (k - n) (by omega) (i + n) (by omega) text b' f (by omega), ← List.drop_drop, same]
    have at_ : ((t[(i : Int).toNat]?).getD 0) = ((t.drop i)[0]?).getD 0 := by rw [Int.toNat_natCast, List.getElem?_drop, Nat.add_zero]
    have all : (t.take (t.length : Int).toNat).drop (i : Int).toNat = t.drop i := by rw [Int.toNat_natCast, Int.toNat_natCast, List.take_length]
    rw [List.length_drop] at hs
    by_cases a : nth (t.drop i) 0 < 128
    · refine go 1 (out ++ [((t.drop i)[0]?).getD 0]) false (by omega) (by omega) ?_ ?_
      · rw [goFix, if_pos rfl, if_pos (by omega), if_pos (by omega), at_, if_pos (show ((t.drop i)[0]?).getD 0 < 128 from a), wrap64 _ (by omega)]
        congr 1; omega
      · rw [fix_next r b _ some, if_pos (by simp [good, a]), decode_ascii' _ some a, List.append_assoc]
        congr 2
        rw [List.take_one, List.head?_eq_getElem?, List.getElem?_eq_getElem some]; rfl
    have step : goFix next done panic rune s r true out b i t = if ((decode (t.drop i)).2 : Int) = 1 then
        (if b then next true out b ((i + 1 : Nat) : Int) t else next true (out ++ r) true ((i + 1 : Nat) : Int) t) else
        next true (out ++ (t.drop i).take (decode (t.drop i)).2) false ((i + (decode (t.drop i)).2 : Nat) : Int) t := by
      rw [goFix, if_pos rfl, if_pos (by omega), if_pos (by omega), at_, if_neg (show ¬ ((t.drop i)[0]?).getD 0 < 128 from a), if_pos (by omega), all, hr]
      dsimp only
      rw [wrap64 (1 + (i : Int)) (by omega), wrap64 ((i : Int) + (decode (t.drop i)).2) (by omega), if_pos (show 0 ≤ (i : Int) ∧ _ ∧ _ by omega),
        show 1 + (i : Int) = ((i + 1 : Nat) : Int) by omega, ← Int.natCast_add, Int.toNat_natCast, Int.toNat_natCast, List.drop_take, Nat.add_sub_cancel_left]
    cases g : good (t.drop i) with
    | true =>
      have two : (decode (t.drop i)).2 ≠ 1 := by simp only [good, Bool.or_eq_true, decide_eq_true_eq] at g; omega
      refine go (decode (t.drop i)).2 _ _ (by omega) (by omega) (step.trans (if_neg (by omega))) ?_
      rw [fix_next r b _ some, g, if_pos rfl, List.append_assoc]
    | false =>
      have one := bad_size _ some g
      rw [if_pos (by omega)] at step
      cases b with
      | true =>
        refine go 1 _ _ (by omega) (by omega) step ?_
        rw [fix_next r true _ some, g]; rfl
      | false =>
        refine go 1 _ _ (by omega) (by omega) step ?_
        rw [fix_next r false _ some, g, List.append_assoc]; rfl

/-- The loop that looks for the first byte to replace. -/
theorem fix_read (fits : Fits s r) (k i : Nat) (h : i + k = s.length) (same : s.take i ++ fix r false (s.drop i) = toValid s r) (f : Nat) (hf : k + s.length + 2 ≤ f) :
    run f false [] false i [] = done (toValid s r) := by
  unfold Fits at fits
  induction k using Nat.strongRecOn generalizing i f with
  | _ k ih =>
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    by_cases z : k = 0
    · refine ends _ _ _ _ _ _ _ ?_
      rw [goFix, if_neg Bool.false_ne_true, if_neg (by omega), if_pos (by decide), ← same, List.drop_eq_nil_of_le (by omega), fix_nil, List.append_nil,
        List.take_of_length_le (by omega)]
    have some : 0 < (s.drop i).length := by rw [List.length_drop]; omega
    have hs := size _ some
    rw [List.length_drop] at hs
    have at_ : runeAt s i = ((decode (s.drop i)).1 : Int) := by rw [runeAt, if_neg (by omega), Int.toNat_natCast]
    have after : nextOffset s i = ((i + (decode (s.drop i)).2 : Nat) : Int) := by rw [nextOffset, if_neg (by omega), Int.toNat_natCast, Int.natCast_add]
    have all : (s.take (s.length : Int).toNat).drop (i : Int).toNat = s.drop i := by rw [Int.toNat_natCast, Int.toNat_natCast, List.take_length]
    have go : good (s.drop i) = true → goFix next done panic rune s r false [] false i [] = next false [] false (nextOffset s i) [] →
        run (f + 1) false [] false i [] = done (toValid s r) := fun g e => by
      rw [goes _ _ _ _ _ _ _ _ _ _ _ e, after]
      refine ih (k - (decode (s.drop i)).2) (by omega) _ (by omega) ?_ f (by omega)
      rw [← same, fix_next r false (s.drop i) some, if_pos g, List.take_add, ← List.drop_drop, List.append_assoc]
    by_cases e : (decode (s.drop i)).1 = 65533
    case neg =>
      refine go (good_other _ some e) ?_
      rw [goFix, if_neg Bool.false_ne_true, if_pos (by omega), at_, if_pos (by omega)]
    have step : goFix next done panic rune s r false [] false i [] = if ((decode (s.drop i)).2 : Int) = 1 then
        next true (s.take i) false 0 (s.drop i) else next false [] false (nextOffset s i) [] := by
      rw [goFix, if_neg Bool.false_ne_true, if_pos (by omega), at_, if_neg (by omega), if_pos (by omega), all, hr]
      dsimp only
      rw [wrap64 _ (by omega), if_neg (show ¬ (s.length : Int) + r.length < 0 by omega), if_pos (show 0 ≤ 0 ∧ _ ∧ _ by omega), if_pos (show 0 ≤ (i : Int) ∧ _ ∧ _ by omega),
        if_neg (or_nonzero _ _ (by omega) (by omega)), Int.toNat_zero, List.drop_zero, List.nil_append, Int.toNat_natCast]
    by_cases one : ((decode (s.drop i)).2 : Int) = 1
    · rw [if_pos one] at step
      rw [goes _ _ _ _ _ _ _ _ _ _ _ step, show (0 : Int) = ((0 : Nat) : Int) from rfl,
        fix_write next done panic rune hr goes ends (s.drop i) (by rw [List.length_drop]; omega) (s.drop i).length 0 (by omega) _ _ f (by rw [List.length_drop]; omega),
        List.drop_zero, same]
    · refine go ?_ (step.trans (if_neg one))
      cases g : good (s.drop i)
      · exact absurd (bad_size _ some g) (by omega)
      · rfl

/-- Go's strings.ToValidUTF8 returns `toValid`. -/
theorem fix_run (fits : Fits s r) (f : Nat) (hf : 2 * s.length + 2 ≤ f) : run f false [] false 0 [] = done (toValid s r) :=
  fix_read next done panic rune hr goes ends fits s.length 0 (by omega) rfl f (by omega)
end

/-! ### Facts about results -/

theorem valid_cons (a : BitVec 8) (s : Text) (h : a.toNat < 128) : valid (a :: s) = valid s := valid_ascii (a :: s) (Nat.zero_lt_succ _) h
theorem valid_drop_zero (s : Text) (n : Nat) (z : n = 0) (h : valid s = true) : valid (s.drop n) = true := by rw [z]; exact h
theorem valid_take_zero (s : Text) (n : Nat) (z : n = 0) : valid (s.take n) = true := by rw [z]; rfl
theorem valid_take_all (s : Text) (n : Nat) (z : s.length ≤ n) (h : valid s = true) : valid (s.take n) = true := by rw [List.take_of_length_le z]; exact h
theorem valid_take_first (s t : Text) (n : Nat) (z : n = s.length) (h : valid s = true) : valid ((s ++ t).take n) = true := by rw [z, List.take_left]; exact h

/-- Text that is cut where a character starts. -/
theorem valid_cut (s : Text) (i : Nat) (h : valid s = true) (first : ((s[i]?).getD 0).toNat < 128 ∨ 192 ≤ ((s[i]?).getD 0).toNat) :
    valid (s.take i) = true ∧ valid (s.drop i) = true := by
  replace first : nth s i < 128 ∨ 192 ≤ nth s i := first
  generalize e : s.length = n
  induction n using Nat.strongRecOn generalizing s i with
  | _ n ih =>
    by_cases z : i = 0
    · rw [z]; exact ⟨rfl, h⟩
    by_cases l : s.length ≤ i
    · rw [List.take_of_length_le l, List.drop_eq_nil_of_le l]; exact ⟨h, rfl⟩
    have some : 0 < s.length := by omega
    have hs := size s some
    have v := h
    rw [valid_next s some, Bool.and_eq_true] at h
    have c := single_first s some h.1
    have len : (s.take (decode s).2).length = (decode s).2 := by rw [List.length_take]; omega
    by_cases k : i < (decode s).2
    · have b := single_bytes _ c
      rw [len, nth_take s _ 0 (by omega)] at b
      rcases b with ⟨one, _⟩ | ⟨_, _, _, b⟩
      · omega
      · have := b i (by omega) k; rw [nth_take s _ i k] at this; omega
    · have := ih (s.length - (decode s).2) (by omega) (s.drop (decode s).2) (i - (decode s).2) h.2 (by rw [nth_drop, show (decode s).2 + (i - (decode s).2) = i by omega]; exact first)
        (by rw [List.length_drop])
      rw [List.drop_drop, show (decode s).2 + (i - (decode s).2) = i by omega] at this
      refine ⟨?_, this.2⟩
      rw [show i = (decode s).2 + (i - (decode s).2) by omega, List.take_add]
      exact valid_joined _ _ (valid_single _ c) this.1

/-- Go finds the first byte of a character with this test. -/
theorem first_byte (b : BitVec 8) (h : b &&& 192 ≠ 128) : b.toNat < 128 ∨ 192 ≤ b.toNat := by
  revert b; decide +kernel

theorem first_byte' (b : BitVec 8) (h : b.toNat &&& 192 ≠ 128) : b.toNat < 128 ∨ 192 ≤ b.toNat := by
  revert b; decide +kernel

theorem toValid_short (s r : Text) : (toValid s r).length ≤ s.length ∨ 1 < r.length := by
  by_cases h : r.length ≤ 1
  · exact .inl (by have := toValid_size s r 1 (Nat.le_refl _) h; omega)
  · exact .inr (by omega)

-- Otherwise Lean can try to calculate them for any text, which takes long.
attribute [irreducible] valid toValid lastRune

def isTrue (t : Expr) : MetaM Expr := mkEq (mkApp (mkConst ``valid) t) (mkConst ``Bool.true)

/-- Prove `goal` with a tactic. -/
def show? (goal : MetaM Expr) (t : TacticM Syntax) : TacticM (Option Expr) := withMainContext do
  let saved ← saveState
  try
    let m ← mkFreshExprSyntheticOpaqueMVar (← goal)
    let rest ← Tactic.run m.mvarId! (Tactic.withoutRecover do evalTactic (← t))
    unless rest.isEmpty do throwError "open goals"
    let e ← instantiateMVars m
    return if e.hasSorry || e.hasExprMVar then none else some e
  catch _ => saved.restore; return none

/-- What the constant `valid t` is. -/
def constant? (t : Expr) : TacticM (Option (Bool × Expr)) := do
  let some bytes ← withMainContext do bytes? t | return none
  let b := valid bytes
  let some h ← show? (mkEq (mkApp (mkConst ``valid) t) (toExpr b)) `(tactic| decide +kernel) | return none
  return some (b, h)

/-- Prove `valid t = true`, given the terms of the goal. -/
partial def proved? (all : Array Expr) (t : Expr) : TacticM (Option Expr) := withMainContext do
  let goal ← isTrue t
  for d in (← getLCtx).decls.toArray.reduceOption do
    if !d.isImplementationDetail && (← instantiateMVars d.type) == goal then return some d.toExpr
  if let some (b, h) ← constant? t then return if b then some h else none
  let small (p : MetaM Expr) : TacticM (Option Expr) := do
    linear? (← instantiateMVars (← p))
  let zero (n : Expr) := small (mkEq n (toExpr (0 : Nat)))
  match t.getAppFnArgs with
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) =>
    let some h ← proved? all a | return none
    let some k ← proved? all b | return none
    return some (mkAppN (mkConst ``valid_joined) #[a, b, h, k])
  | (``List.cons, #[_, a, b]) =>
    let some k ← proved? all b | return none
    let some h ← show? (do mkLt (← mkAppM ``BitVec.toNat #[a]) (toExpr 128)) `(tactic| first | omega | decide) | return none
    return some (← mkEqTrans (mkApp3 (mkConst ``valid_cons) a b h) k)
  | (``toValid, #[s, r]) =>
    if let some h ← proved? all r then return some (mkApp3 (mkConst ``toValid_valid) s r h)
    let some h ← proved? all s | return none
    let same := mkApp3 (mkConst ``toValid_same) s r h
    return some (← mkEqTrans (← mkCongrArg (mkConst ``valid) same) h)
  | (``List.drop, #[_, n, s]) =>
    let some h ← proved? all s | return none
    if let some z ← zero n then return some (mkAppN (mkConst ``valid_drop_zero) #[s, n, z, h])
    return (← cut? s n h).map (·.2)
  | (``List.take, #[_, n, s]) =>
    if let some z ← zero n then return some (mkAppN (mkConst ``valid_take_zero) #[s, n, z])
    if let (``HAppend.hAppend, #[_, _, _, _, a, b]) := s.getAppFnArgs then
      if let some h ← proved? all a then
        if let some z ← show? (do mkEq n (← mkAppM ``List.length #[a])) `(tactic| (simp only [List.length_append, List.length_cons, List.length_nil] at *; omega)) then
          return some (mkAppN (mkConst ``valid_take_first) #[a, b, n, z, h])
    let some h ← proved? all s | return none
    let len ← mkAppM ``List.length #[s]
    if let some z ← small (mkLe len n) then return some (mkAppN (mkConst ``valid_take_all) #[s, n, z, h])
    if all.contains (mkApp (mkConst ``lastRune) s) then
      let short := (mkApp (mkConst ``last_shorter) s)
      let .forallE _ most _ _ ← inferType short | return none
      if let some m ← small (pure most) then
        let some known ← show? (return (← inferType (mkAppN short #[m, h, n])).bindingDomain!) `(tactic| (
          have := last_known $(← Term.exprToSyntax s)
          omega)) | return none
        return some (mkAppN short #[m, h, n, known])
    return (← cut? s n h).map (·.1)
  | _ => return none
where
  /-- Whether a character starts at `n`. -/
  cut? (s n h : Expr) : TacticM (Option (Expr × Expr)) := do
    let whole := mkAppN (mkConst ``valid_cut) #[s, n, h]
    let .forallE _ first _ _ ← inferType whole | return none
    let some k ← show? (return first) `(tactic| first | omega | (apply first_byte'; assumption) | (apply first_byte; first | assumption | (simp_all; done))) | return none
    let both := mkApp whole k
    return some (← mkAppM ``And.left #[both], ← mkAppM ``And.right #[both])

/-- Make `valid t` simpler, if the text starts with something that is valid. -/
partial def shorter? (all : Array Expr) (t : Expr) : TacticM (Option (Expr × Expr)) := do
  let next : Option (Expr × Expr) ← match t.getAppFnArgs with
    | (``HAppend.hAppend, #[_, _, _, _, a, b]) => do
      let some h ← proved? all a | pure none
      pure (some (b, mkApp3 (mkConst ``valid_append) a b h))
    | (``List.cons, #[_, a, b]) => do
      let some h ← show? (do mkLt (← mkAppM ``BitVec.toNat #[a]) (toExpr 128)) `(tactic| first | omega | decide) | pure none
      pure (some (b, mkApp3 (mkConst ``valid_cons) a b h))
    | _ => pure none
  let some (b, h) := next | return none
  let some (c, k) ← shorter? all b | return some (b, h)
  return some (c, ← withMainContext <| mkEqTrans h k)

/-- Add what is known about each result. -/
elab "valid_facts" : tactic => do
  let all ← allTerms
  let mut found := false
  for e in all do
    if e.hasLooseBVars then continue
    match e.getAppFnArgs with
    | (``lastRune, #[s]) =>
      found := true
      learn (return mkApp (mkConst ``last_known) s)
      if let some h ← proved? all s then
        let good := mkApp (mkConst ``last_good) s
        let .forallE _ most _ _ ← inferType good | continue
        if let some m ← linear? most then learn (return mkAppN good #[m, h])
    | (``toValid, #[s, r]) =>
      found := true
      let (s?, r?) ← withMainContext do return (← bytes? s, ← bytes? r)
      if let (some a, some b) := (s?, r?) then
        let value ← mkListLit (mkApp (mkConst ``BitVec) (toExpr 8)) ((toValid a b).map toExpr)
        if let some h ← show? (mkEq e value) `(tactic| decide +kernel) then learn (pure h); continue
      if let some r := r? then
        let k := max 1 r.length
        let size ← show? (do mkLe (← mkAppM ``List.length #[e]) (← mkAppM ``HMul.hMul #[toExpr k, ← mkAppM ``List.length #[s]]))
          `(tactic| exact toValid_size _ _ _ (by decide) (by decide))
        if let some h := size then learn (pure h)
      if let some h ← proved? all s then learn (return mkApp3 (mkConst ``toValid_same) s (e.getArg! 1) h)
    | (``valid, #[t]) =>
      found := true
      if let some (_, h) ← constant? t then learn (pure h)
      -- The theorems write the types of a text in another way, and later steps compare terms.
      else if let some h ← proved? all t then learn (do mkExpectedTypeHint h (← isTrue t))
      else if let some (b, h) ← shorter? all t then learn (do mkExpectedTypeHint h (← mkEq (mkApp (mkConst ``valid) t) (mkApp (mkConst ``valid) b)))
    | _ => pure ()
  unless found do throwError "no result"

/-- Prove that Go can hold the sum of the lengths. -/
elab "valid_fits" : tactic => do
  unless (← instantiateMVars (← getMainTarget)).isAppOf ``Fits do throwError "another goal"
  evalTactic (← `(tactic| (
    unfold Fits
    first
    | omega
    | ((try valid_facts); (try simp only [List.length_append, List.length_take, List.length_drop, List.length_cons, List.length_nil] at *); omega))))

/-- Prove a goal about the results. -/
elab "valid_rule" : tactic => do
  evalTactic (← `(tactic| ((try simp only [ne_eq, Classical.not_not] at *); (try subst_vars))))
  let goal ← instantiateMVars (← getMainTarget)
  if let some (_, a, b) := goal.eq? then
    if a.isAppOfArity ``valid 1 && b.isConstOf ``Bool.true then
      if let some h ← proved? (← allTerms) a.appArg! then
        closeMainGoal `valid_rule h
        return
  evalTactic (← `(tactic| (valid_facts; first | assumption | omega | (simp_all; done) | (simp_all; omega))))

/-! ### Finding the functions in a generated model -/

/-- Show that the function `n` in a model is utf8.DecodeRuneInString. -/
elab "exact_rune " n:ident : tactic => do
  let t ← linkRune n.getId (← `(64))
  evalTactic (← `(tactic| exact $t))

/-- Commands that show that the function `n` in a model is utf8.ValidString. -/
def validLinks (n : Name) : Array Syntax := Id.run do
  let #[impl, run, step, next, done, panic, t0, t1, t2, written] := idents n
    #["implementation", "run", "step", "Step.next", "Step.done", "Step.panic", "byteTable0", "byteTable1", "byteTable2", "written"] | return #[]
  let #[word] := idents (callee n 0) #["implementation"] | return #[]
  let #[check, value, stop] := idents .anonymous #["Vergo.Outcome.bindOr", "Vergo.Outcome.done", "Vergo.Outcome.panic"] | return #[]
  return #[Unhygienic.run `(command|
    theorem $written (s : Text) (_ : 0 ≤ (s.length : Int)) (f : Nat) (hf : 2 * s.length + 2 ≤ f) : $impl s f = $done (valid s) := by
      have t : $t0 = firsts := rfl
      exact valid_run $next $done $panic (fun s k => $check ($word s) k $panic) $t0 $t1 $t2
        (fun s h => by
          obtain ⟨w, e, all⟩ := word_ascii $value $stop s h
          refine ⟨w, fun k => ?_, all⟩
          have e : $word s = _ := e
          show $check ($word s) k $panic = _
          rw [e]; rfl)
        (by rw [t]; exact firsts_eq) (by decide) (by decide) (run := $run s)
        (by intro f b x b' x' h; have h : $step s b x = _ := h; rw [$run:ident, h])
        (by intro f b x r h; have h : $step s b x = _ := h; rw [$run:ident, h]) false s f hf)]

/-- Commands that show that the function `n` is utf8.DecodeLastRuneInString. -/
def lastLinks (n : Name) : Array Syntax := Id.run do
  let #[impl, entry, run, step, next, done, panic, reads, written] := idents n
    #["implementation", "entry", "run", "step", "Step.next", "Step.done", "Step.panic", "reads", "written"] | return #[]
  let #[start] := idents (callee n 0) #["implementation"] | return #[]
  let #[rune] := idents (callee n 1) #["implementation"] | return #[]
  let #[check, value] := idents .anonymous #["Vergo.Outcome.bindOr", "Vergo.Outcome.done"] | return #[]
  return Unhygienic.run do return #[
    ← `(command| theorem $reads (s : Text) : $rune s = $value (((decode s).1 : Int), ((decode s).2 : Int)) := by
      revert s; exact_rune $(mkIdent (callee n 1))),
    ← `(command| theorem $written (s : Text) (_ : 0 ≤ (s.length : Int)) (f : Nat) (hf : 5 ≤ f) : $impl s f =
        if (s.length : Int) = 0 ∨ 0 ≤ (BitVec.ofInt 64 ((s.length : Int) - 1)).toInt then $done (lastRune s).1 (lastRune s).2 else $panic := by
      have same : ∀ b : BitVec 8, $start b = starts b.toNat := by decide +kernel
      exact last_run $next $done $panic $start (fun s k => $check ($rune s) k $panic) (run := $run s) same
        (fun s k => by show $check ($rune s) k $panic = _; rw [$reads:ident s]; rfl)
        (by intro f s0 s1 s2 t0 t1 t2 h; have h : $step s s0 s1 s2 = _ := h; rw [$run:ident, h])
        (by intro f s0 s1 s2 r0 r1 h; have h : $step s s0 s1 s2 = _ := h; rw [$run:ident, h]) (fun f => $impl s f)
        (by intro f r0 r1 h; have h : $entry s = _ := h; show $impl s f = _; rw [$impl:ident, h])
        (by intro f t0 t1 t2 h; have h : $entry s = _ := h; show $impl s f = _; rw [$impl:ident, h])
        (by intro f h; have h : $entry s = _ := h; show $impl s f = _; rw [$impl:ident, h]) f hf)]

/-- Commands that show that the function `n` is strings.ToValidUTF8. -/
def fixLinks (n : Name) : Array Syntax := Id.run do
  let #[impl, run, step, next, done, panic, reads, written] := idents n
    #["implementation", "run", "step", "Step.next", "Step.done", "Step.panic", "reads", "written"] | return #[]
  let #[rune] := idents (callee n 0) #["implementation"] | return #[]
  let #[check, value] := idents .anonymous #["Vergo.Outcome.bindOr", "Vergo.Outcome.done"] | return #[]
  return Unhygienic.run do return #[
    ← `(command| theorem $reads (s : Text) : $rune s = $value (((decode s).1 : Int), ((decode s).2 : Int)) := by
      revert s; exact_rune $(mkIdent (callee n 0))),
    ← `(command| theorem $written (s r : Text) (h : Fits s r) (f : Nat) (hf : 2 * s.length + 2 ≤ f) : $impl s r f = $done (toValid s r) :=
      fix_run $next $done $panic (fun s k => $check ($rune s) k $panic) (run := $run s r)
        (fun s k => by show $check ($rune s) k $panic = _; rw [$reads:ident s]; rfl)
        (by intro f s0 s1 s2 s3 s4 t0 t1 t2 t3 t4 h; have h : $step s r s0 s1 s2 s3 s4 = _ := h; rw [$run:ident, h])
        (by intro f s0 s1 s2 s3 s4 x h; have h : $step s r s0 s1 s2 s3 s4 = _ := h; rw [$run:ident, h]) h f hf)]

elab "link_validstring " n:ident : command => linkFunction (validLinks n.getId)
elab "link_decodelastruneinstring " n:ident : command => linkFunction (lastLinks n.getId)
elab "link_tovalidutf8 " n:ident : command => linkFunction (fixLinks n.getId)

end RuleValid
