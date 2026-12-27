import Contract
open Contract

-- A small number survives the round trip through an int of either size.
theorem small64 (x : Int) (h : -1073741824 ≤ x ∧ x < 1073741824) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

theorem small32 (x : Int) (h : -1073741824 ≤ x ∧ x < 1073741824) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

theorem half (x : Int) : x >>> (1 : Nat) = x / 2 := by simp [Int.shiftRight_eq_div_pow]

set_option maxRecDepth 10000

-- The search halves a range inside the table until it is empty. Each step makes
-- the range shorter, so its length is enough fuel. The position is not negative.
macro "search_ends" small:ident v:ident fuel:ident h:ident step:ident run:ident size:num : tactic => `(tactic| (
  have ends : ∀ (fuel : Nat) (lo hi : Int), 0 ≤ lo → lo ≤ hi → hi ≤ $size → hi - lo < fuel →
      ∃ i found, $run $v fuel lo hi = .done i found ∧ 0 ≤ i := by
    intro fuel
    induction fuel with
    | zero => intros; omega
    | succ fuel ih =>
      intro lo hi h0 h1 h2 h3
      rw [$run:ident, $step:ident]
      by_cases less : lo < hi
      · simp only [less, if_true]
        rw [$small:ident (hi - lo) (by omega), half, $small:ident (lo + (hi - lo) / 2) (by omega), $small:ident (1 + (lo + (hi - lo) / 2)) (by omega)]
        rw [if_pos ⟨by omega, (show lo + (hi - lo) / 2 < $size by omega)⟩]
        split
        · rename_i next
          split at next <;> cases next
          · exact ih _ _ (by omega) (by omega) h2 (by omega)
          · exact ih _ _ h0 (by omega) (by omega) (by omega)
        · rename_i other
          split at other <;> exact absurd rfl (other _ _)
      · simp only [less, if_false]
        by_cases inside : lo < $size
        · simp only [inside, if_true]
          rw [if_pos ⟨h0, inside⟩]
          exact ⟨_, _, rfl, h0⟩
        · simp only [inside, if_false]
          exact ⟨_, _, rfl, h0⟩
  have := $h; exact ends $fuel 0 $size (by omega) (by omega) (by omega) (by omega)))

-- IsPrint

namespace IsPrint

-- The four tables have other sizes in Go 1.26 and Go 1.27.
theorem search0 (v : BitVec 16) (fuel : Nat) (h : 1000 ≤ fuel) :
    ∃ i found, Callee0.Callee0.Callee1.Callee0.Callee0.implementation v fuel = .done i found ∧ 0 ≤ i := by
  first
    | search_ends small64 v fuel h Callee0.Callee0.Callee1.Callee0.Callee0.step Callee0.Callee0.Callee1.Callee0.Callee0.run 412
    | search_ends small32 v fuel h Callee0.Callee0.Callee1.Callee0.Callee0.step Callee0.Callee0.Callee1.Callee0.Callee0.run 412
    | search_ends small64 v fuel h Callee0.Callee0.Callee1.Callee0.Callee0.step Callee0.Callee0.Callee1.Callee0.Callee0.run 424
    | search_ends small32 v fuel h Callee0.Callee0.Callee1.Callee0.Callee0.step Callee0.Callee0.Callee1.Callee0.Callee0.run 424

theorem search1 (v : BitVec 16) (fuel : Nat) (h : 1000 ≤ fuel) :
    ∃ i found, Callee0.Callee0.Callee1.Callee0.Callee1.implementation v fuel = .done i found ∧ 0 ≤ i := by
  first
    | search_ends small64 v fuel h Callee0.Callee0.Callee1.Callee0.Callee1.step Callee0.Callee0.Callee1.Callee0.Callee1.run 132
    | search_ends small32 v fuel h Callee0.Callee0.Callee1.Callee0.Callee1.step Callee0.Callee0.Callee1.Callee0.Callee1.run 132
    | search_ends small64 v fuel h Callee0.Callee0.Callee1.Callee0.Callee1.step Callee0.Callee0.Callee1.Callee0.Callee1.run 133
    | search_ends small32 v fuel h Callee0.Callee0.Callee1.Callee0.Callee1.step Callee0.Callee0.Callee1.Callee0.Callee1.run 133

theorem search2 (v : BitVec 32) (fuel : Nat) (h : 1000 ≤ fuel) :
    ∃ i found, Callee0.Callee0.Callee1.Callee0.Callee2.implementation v fuel = .done i found ∧ 0 ≤ i := by
  first
    | search_ends small64 v fuel h Callee0.Callee0.Callee1.Callee0.Callee2.step Callee0.Callee0.Callee1.Callee0.Callee2.run 566
    | search_ends small32 v fuel h Callee0.Callee0.Callee1.Callee0.Callee2.step Callee0.Callee0.Callee1.Callee0.Callee2.run 566
    | search_ends small64 v fuel h Callee0.Callee0.Callee1.Callee0.Callee2.step Callee0.Callee0.Callee1.Callee0.Callee2.run 508
    | search_ends small32 v fuel h Callee0.Callee0.Callee1.Callee0.Callee2.step Callee0.Callee0.Callee1.Callee0.Callee2.run 508

theorem search3 (v : BitVec 16) (fuel : Nat) (h : 1000 ≤ fuel) :
    ∃ i found, Callee0.Callee0.Callee1.Callee0.Callee3.implementation v fuel = .done i found ∧ 0 ≤ i := by
  first
    | search_ends small64 v fuel h Callee0.Callee0.Callee1.Callee0.Callee3.step Callee0.Callee0.Callee1.Callee0.Callee3.run 120
    | search_ends small32 v fuel h Callee0.Callee0.Callee1.Callee0.Callee3.step Callee0.Callee0.Callee1.Callee0.Callee3.run 120
    | search_ends small64 v fuel h Callee0.Callee0.Callee1.Callee0.Callee3.step Callee0.Callee0.Callee1.Callee0.Callee3.run 112
    | search_ends small32 v fuel h Callee0.Callee0.Callee1.Callee0.Callee3.step Callee0.Callee0.Callee1.Callee0.Callee3.run 112

-- i with its last bit cleared, and with it set, are the two ends of a range in
-- the table. A table with an even size has both.
theorem above (n : Nat) : (n ||| 1) = 2 * (n / 2) + 1 := by
  have a := Nat.or_div_two (a := n) (b := 1)
  have b := (Nat.or_mod_two_eq_one (a := n) (b := 1)).2 (.inr rfl)
  simp at a
  omega

theorem small_nat {w : Nat} (x : BitVec w) (bound : Nat) (h : x.toNat < bound) (fits : 2 * bound ≤ 2 ^ w) :
    0 ≤ x.toInt ∧ x.toInt < bound := by
  rw [BitVec.toInt_eq_toNat_of_lt (by omega)]; omega

theorem back {w : Nat} (i : Int) (h : 0 ≤ i) (b : i < 1000) (wide : 2000 ≤ 2 ^ w) : (BitVec.ofInt w i).toNat = i.toNat := by
  rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt h (by omega)]

theorem first_end {w : Nat} (i : Int) (h : 0 ≤ i) (size : Nat) (b : i < size) (s : size ≤ 1000) (wide : 2000 ≤ 2 ^ w) :
    0 ≤ (BitVec.ofInt w i &&& ~~~(BitVec.ofInt w 1)).toInt ∧ (BitVec.ofInt w i &&& ~~~(BitVec.ofInt w 1)).toInt < size := by
  apply small_nat _ _ _ (by omega)
  have e := back i h (by omega) wide
  have := Nat.and_le_left (n := (BitVec.ofInt w i).toNat) (m := (~~~(BitVec.ofInt w 1)).toNat)
  rw [BitVec.toNat_and]; omega

theorem last_end {w : Nat} (i : Int) (h : 0 ≤ i) (size : Nat) (b : i < size) (s : size ≤ 1000) (wide : 2000 ≤ 2 ^ w)
    (even : size % 2 = 0) :
    0 ≤ (BitVec.ofInt w i ||| BitVec.ofInt w 1).toInt ∧ (BitVec.ofInt w i ||| BitVec.ofInt w 1).toInt < size := by
  apply small_nat _ _ _ (by omega)
  have o : (BitVec.ofInt w 1).toNat = 1 := back 1 (by omega) (by omega) wide
  rw [BitVec.toNat_or, o, above, back i h (by omega) wide]; omega

theorem size_eq (n : Nat) : ((List.replicate n 0 : List (BitVec 8)).length : Int) = (n : Nat) := by simp

attribute [local irreducible] Callee0.Callee0.Callee1.Callee0.table0 Callee0.Callee0.Callee1.Callee0.table1

set_option maxHeartbeats 1000000 in
theorem ends (r : Int) (fuel : Nat) (h : 1000 ≤ fuel) : ∃ b, Callee0.Callee0.Callee1.Callee0.implementation r fuel = .done b := by
  obtain ⟨i0, f0, e0, p0⟩ := search0 (BitVec.ofInt 16 r) fuel h
  obtain ⟨i1, f1, e1, p1⟩ := search1 (BitVec.ofInt 16 r) fuel h
  obtain ⟨i2, f2, e2, p2⟩ := search2 (BitVec.ofInt 32 r) fuel h
  obtain ⟨i3, f3, e3, p3⟩ := search3 (BitVec.ofInt 16 (BitVec.ofInt 32 (r - (65536 : Int))).toInt) fuel h
  unfold Callee0.Callee0.Callee1.Callee0.implementation
  rw [e0, e1, e2, e3]
  simp only [Callee0.Callee0.Callee1.Callee0.ran0, Callee0.Callee0.Callee1.Callee0.ran1, Callee0.Callee0.Callee1.Callee0.ran2, Callee0.Callee0.Callee1.Callee0.ran3, Vergo.Run.bind, size_eq]
  repeat' split
  all_goals first
    | exact ⟨_, rfl⟩
    | (exfalso; rename_i no; apply no; with_reducible apply first_end <;> first | assumption | omega)
    | (exfalso; rename_i no; apply no; with_reducible apply last_end <;> first | assumption | omega)

end IsPrint

-- The model has the 16 digits as a list. The bits that pick one always fit.
macro "digitCount" : term => `(
  (([48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 97, 98, 99, 100, 101, 102] : List (BitVec 8)).length : Int))

theorem digit (x : BitVec 32) :
    0 ≤ (x &&& BitVec.ofInt 32 15).toInt ∧ (x &&& BitVec.ofInt 32 15).toInt < digitCount := by
  apply IsPrint.small_nat _ 16 _ (by omega)
  have o : (BitVec.ofInt 32 15).toNat = 15 := rfl
  rw [BitVec.toNat_and, o]
  exact Nat.lt_succ_of_le Nat.and_le_right

theorem high_digit (x : BitVec 8) : (x >>> (4 : Nat)).toNat < 16 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

theorem low_digit (x : BitVec 8) : (x &&& 15).toNat < 16 := by
  rw [BitVec.toNat_and]; exact Nat.lt_succ_of_le Nat.and_le_right

theorem index {w : Nat} (n : Nat) (h : n < 16) (wide : 32 ≤ 2 ^ w) :
    0 ≤ (BitVec.ofNat w n).toInt ∧ (BitVec.ofNat w n).toInt < digitCount :=
  IsPrint.small_nat _ 16 (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h) (by omega)

macro "digit_inside" : tactic => `(tactic| (
  with_reducible apply index
  · first
    | with_reducible exact high_digit _
    | with_reducible exact low_digit _
  · decide))

-- appendEscapedRune

namespace AppendEscapedRune

theorem rune_added (p : List (BitVec 8)) (r : Int) : ∃ t, Callee0.Callee0.Callee1.Callee2.implementation p r = p ++ t := by
  unfold Callee0.Callee0.Callee1.Callee2.implementation Callee0.Callee0.Callee1.Callee2.Callee0.implementation
  repeat' split
  all_goals exact ⟨_, rfl⟩

-- Writes at most eight digits.
theorem digits_added (buf : List (BitVec 8)) (r : Int) (q : BitVec 8) (a g : Bool) (budget : Nat) :
    ∀ (fuel : Nat) (s0 : Bool) (s1 : List (BitVec 8)) (s2 s3 : Int), -4 ≤ s2 → s2 ≤ 28 → s2 + 4 < 4 * fuel →
      ∃ t, Callee0.Callee0.Callee1.run buf r q a g budget fuel s0 s1 s2 s3 = .done (s1 ++ t) := by
  intro fuel
  induction fuel with
  | zero => intros; omega
  | succ fuel ih =>
    intro s0 s1 s2 s3 low high enough
    rw [Callee0.Callee0.Callee1.run, Callee0.Callee0.Callee1.step]
    by_cases more : s2 ≥ 0
    · have back : (BitVec.ofInt 64 (s2 - 4)).toInt = s2 - 4 := small64 _ (by omega)
      have back' : (BitVec.ofInt 32 (s2 - 4)).toInt = s2 - 4 := small32 _ (by omega)
      cases s0
      all_goals
        simp only [more, if_true, if_false, Bool.false_eq_true]
        first | rw [back] | rw [back']
        rw [if_pos (digit _)]
        obtain ⟨t, e⟩ := ih _ (s1 ++ _) (s2 - 4) _ (by omega) (by omega) (by omega)
        exact ⟨_, by simp only []; rw [e, List.append_assoc]⟩
    · refine ⟨[], ?_⟩
      cases s0 <;> simp [more]

-- What the function has before its loop: the text so far starts with buf, and
-- the loop writes at most eight digits.
def Started (buf : List (BitVec 8)) : Callee0.Callee0.Callee1.Step → Prop
  | .done out => ∃ t, out = buf ++ t
  | .next _ out s2 _ => (∃ t, out = buf ++ t) ∧ -4 ≤ s2 ∧ s2 ≤ 28
  | _ => False

theorem started_if {c : Prop} [Decidable c] {buf : List (BitVec 8)} {x y : Callee0.Callee0.Callee1.Step}
    (yes : c → Started buf x) (no : ¬c → Started buf y) : Started buf (if c then x else y) := by
  by_cases h : c
  · rw [if_pos h]; exact yes h
  · rw [if_neg h]; exact no h

theorem started (buf : List (BitVec 8)) (r : Int) (fuel : Nat) (h : 1000 ≤ fuel) :
    Started buf (Callee0.Callee0.Callee1.entry buf r 34 false false fuel) := by
  obtain ⟨printable, e⟩ := IsPrint.ends r fuel h
  obtain ⟨t, added⟩ := rune_added buf r
  unfold Callee0.Callee0.Callee1.entry
  rw [e, added]
  simp only [Callee0.Callee0.Callee1.ran0, Vergo.Run.bind, Bool.false_eq_true, if_false, List.append_assoc]
  repeat' (apply started_if <;> intro)
  all_goals first
    | exact ⟨_, rfl⟩
    | exact ⟨⟨_, rfl⟩, by omega, by omega⟩
    | (exfalso; rename_i no; apply no; digit_inside)

theorem ends (buf : List (BitVec 8)) (r : Int) (fuel : Nat) (h : 1000 ≤ fuel) :
    ∃ t, Callee0.Callee0.Callee1.implementation buf r 34 false false fuel = .done (buf ++ t) := by
  have first := started buf r fuel h
  unfold Callee0.Callee0.Callee1.implementation
  generalize Callee0.Callee0.Callee1.entry buf r 34 false false fuel = state at *
  cases state with
  | done out => obtain ⟨t, e⟩ := first; exact ⟨t, by rw [e]⟩
  | next s0 out s2 s3 =>
    obtain ⟨⟨t, e⟩, low, high⟩ := first
    obtain ⟨u, d⟩ := digits_added buf r 34 false false fuel fuel s0 out s2 s3 low high (by omega)
    exact ⟨t ++ u, by simp only []; rw [d, e, List.append_assoc]⟩
  | _ => exact first.elim

end AppendEscapedRune

-- DecodeRuneInString

namespace DecodeRune

-- The table of first bytes: a value below 240 has the length of the rune, at
-- least 2, in its lowest three bits.
theorem first_bytes : ∀ n : Fin 256,
    BitVec.ofNat 8 ((Callee0.Callee0.Callee0.Callee0.byteTable0[n.val]?).getD 0) ≥ 240 ∨
    2 ≤ ((BitVec.ofNat 8 ((Callee0.Callee0.Callee0.Callee0.byteTable0[n.val]?).getD 0)) &&& 7).toNat := by
  decide +kernel

theorem size64 (x : BitVec 8) : (BitVec.ofNat 64 x.toNat).toInt = x.toNat := by
  have := x.isLt
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega

theorem size32 (x : BitVec 8) : (BitVec.ofNat 32 x.toNat).toInt = x.toNat := by
  have := x.isLt
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega

-- The width of a rune is at least 1 and does not go past the end of s.
def Within (s : List (BitVec 8)) : Vergo.Outcome (Int × Int) → Prop
  | .done (_, w) => 1 ≤ w ∧ w ≤ s.length
  | .panic => False

theorem within_if {c : Prop} [Decidable c] {s : List (BitVec 8)} {x y : Vergo.Outcome (Int × Int)}
    (yes : c → Within s x) (no : ¬c → Within s y) : Within s (if c then x else y) := by
  by_cases h : c
  · rw [if_pos h]; exact yes h
  · rw [if_neg h]; exact no h

set_option linter.unusedSimpArgs false in
theorem long_rune (s : List (BitVec 8)) (h : 0 < s.length) :
    Within s (Callee0.Callee0.Callee0.Callee0.implementation s) := by
  have table := first_bytes ⟨((s[Int.toNat 0]?).getD 0).toNat, ((s[Int.toNat 0]?).getD 0).isLt⟩
  dsimp only at table
  unfold Callee0.Callee0.Callee0.Callee0.implementation
  simp only [size64, size32] at *
  generalize BitVec.ofNat 8 ((Callee0.Callee0.Callee0.Callee0.byteTable0[((s[Int.toNat 0]?).getD 0).toNat]?).getD 0) = x at *
  generalize (x &&& 7).toNat = n at *
  repeat' (apply within_if <;> intro)
  all_goals first
    | (show 1 ≤ _ ∧ _ ≤ _; omega)
    | (exfalso; rcases table with t | t
       · contradiction
       · omega)
    | (exfalso; omega)

theorem ends (s : List (BitVec 8)) (h : 0 < s.length) :
    ∃ r w, Callee0.Callee0.Callee0.implementation s = .done (r, w) ∧ 1 ≤ w ∧ w ≤ s.length := by
  have long := long_rune s h
  unfold Callee0.Callee0.Callee0.implementation
  cases e : Callee0.Callee0.Callee0.Callee0.implementation s with
  | panic => rw [e] at long; exact long.elim
  | done x =>
  rw [e] at long
  obtain ⟨r, w⟩ := x
  obtain ⟨low, high⟩ : 1 ≤ w ∧ w ≤ (s.length : Int) := long
  simp only [Vergo.Outcome.bind]
  repeat' split
  all_goals first
    | exact ⟨_, _, rfl, by omega, by omega⟩
    | (exfalso; omega)

end DecodeRune

-- appendQuotedWith

namespace AppendQuoted

-- Each step takes at least one byte from the text s1 and adds to the result s0.
theorem loop_ends (buf s : List (BitVec 8)) (budget : Nat) (h : 1000 ≤ budget) :
    ∀ (fuel : Nat) (s0 s1 : List (BitVec 8)), s1.length < fuel →
      ∃ t, Callee0.Callee0.run buf s 34 false false budget fuel s0 s1 = .done (s0 ++ t ++ [34]) := by
  intro fuel
  induction fuel with
  | zero => intros; omega
  | succ fuel ih =>
    intro s0 s1 enough
    rw [Callee0.Callee0.run, Callee0.Callee0.step]
    by_cases more : (s1.length : Int) > 0
    · obtain ⟨r, w, e, low, high⟩ := DecodeRune.ends s1 (by omega)
      obtain ⟨t, a⟩ := AppendEscapedRune.ends s0 r budget h
      have rest : ∀ s0', ∃ t, Callee0.Callee0.run buf s 34 false false budget fuel s0'
          ((s1.take (Int.toNat (s1.length : Int))).drop (Int.toNat w)) = .done (s0' ++ t ++ [34]) := by
        intro s0'; apply ih; simp; omega
      have start : 0 ≤ 0 ∧ 0 < (s1.length : Int) := by omega
      have cut : 0 ≤ w ∧ w ≤ (s1.length : Int) ∧ (s1.length : Int) ≤ (s1.length : Int) := by omega
      simp only [if_pos more, e, a, Vergo.Outcome.bindOr, Callee0.Callee0.ran1, Vergo.Run.bind, if_pos start, if_pos cut]
      have escape : ∀ a b : BitVec 8, ∃ t, Callee0.Callee0.run buf s 34 false false budget fuel (s0 ++ ([92, 120] ++ ([a] ++ [b])))
          ((s1.take (Int.toNat (s1.length : Int))).drop (Int.toNat w)) = .done (s0 ++ (t ++ [34])) := by
        intro a b
        obtain ⟨u, d⟩ := rest (s0 ++ ([92, 120] ++ ([a] ++ [b])))
        exact ⟨[92, 120, a, b] ++ u, by rw [d]; simp⟩
      by_cases one : w = 1
      · by_cases invalid : r = 65533
        · simp only [if_pos one, if_pos invalid]
          rw [if_pos (by digit_inside), if_pos (by digit_inside)]
          simp only [List.append_assoc]
          exact escape _ _
        · obtain ⟨u, d⟩ := rest (s0 ++ t)
          simp only [if_pos one, if_neg invalid]
          exact ⟨t ++ u, by rw [d]; simp only [List.append_assoc]⟩
      · obtain ⟨u, d⟩ := rest (s0 ++ t)
        simp only [if_neg one]
        exact ⟨t ++ u, by rw [d]; simp only [List.append_assoc]⟩
    · exact ⟨[], by simp only [if_neg more, List.append_nil]⟩

end AppendQuoted

theorem proved : Contract := by
  intro s short
  refine ⟨s.length + 1000, fun fuel enough => ?_⟩
  obtain ⟨t, e⟩ := AppendQuoted.loop_ends [] s fuel (by omega) fuel [34] s (by omega)
  have quoted : Callee0.Callee0.implementation [] s 34 false false fuel = .done (34 :: t ++ [34]) := e
  unfold Target.intLimit at short
  have room : ∀ x : Int, 0 ≤ x → 0 ≤ Int.tdiv x 2 ∧ Int.tdiv x 2 ≤ x := by
    intro x h; rw [Int.tdiv_eq_ediv_of_nonneg h]; omega
  have fits : ∀ x : Int, 0 ≤ x → x < 2147483648 → (BitVec.ofInt 32 x).toInt = x := by
    intro x h g; rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have fits' : ∀ x : Int, 0 ≤ x → x < 9223372036854775808 → (BitVec.ofInt 64 x).toInt = x := by
    intro x h g; rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have half := room (3 * (s.length : Int)) (by omega)
  refine ⟨t, ?_⟩
  unfold implementation Callee0.implementation
  first
    | rw [fits (3 * (s.length : Int)) (by omega) (by omega), fits _ half.1 (by omega)]
    | rw [fits' (3 * (s.length : Int)) (by omega) (by omega), fits' _ half.1 (by omega)]
  rw [if_pos ⟨by omega, half.1⟩]
  have none : (List.replicate (Int.toNat 0) 0 : List (BitVec 8)) = [] := rfl
  rw [none, quoted]
  rfl
