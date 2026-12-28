import Contract
open Contract

-- An int of 32 bits needs other lemmas than one of 64 bits.
set_option linter.unusedSimpArgs false

abbrev Text := List (BitVec 8)

-- An int of either size holds a number that is in its range.
theorem small64 (x : Int) (low : -9223372036854775808 ≤ x) (high : x < 9223372036854775808) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

theorem small32 (x : Int) (low : -2147483648 ≤ x) (high : x < 2147483648) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

-- Proves a statement about positions and lengths. The first line replaces every
-- int by the number that it holds.
macro "numbers" : tactic => `(tactic| (
  try simp (disch := omega) only [small64, small32, List.length_set, List.length_take, List.length_drop, List.length_nil, Int.toNat_natCast, true_and, and_true] at *
  try omega))

theorem either {α : Type} (P : α → Prop) {c : Prop} [Decidable c] {x y : α} (yes : c → P x) (no : ¬c → P y) :
    P (if c then x else y) := by
  by_cases h : c
  · rw [if_pos h]; exact yes h
  · rw [if_neg h]; exact no h

-- parseIPv4Fields returns four bytes or an error. The model has it twice. Its loop
-- goes over the text s5 with the position s3. The number of dots is s1.
macro "fields_end" Good:ident once:ident ends:ident Step:ident step:ident run:ident entry:ident implementation:ident : command => `(
  def $Good (s3 : Int) (length : Nat) : $Step → Prop
    | .done r failed => failed = false → r.length = 4
    | .next _ t1 _ t3 t4 t5 => t4.length = 4 ∧ 0 ≤ t1 ∧ t1 ≤ 3 ∧ t3 = s3 + 1 ∧ t5.length = length ∧ s3 < length
    | _ => False

  theorem $once (s : Text) (off till s0 s1 s2 s3 : Int) (s4 s5 : Text) (short : s5.length < Target.intLimit)
      (four : s4.length = 4) (h0 : 0 ≤ s1) (h1 : s1 ≤ 3) (h2 : 0 ≤ s3) (h3 : s3 ≤ s5.length) :
      $Good s3 s5.length ($step s off till s0 s1 s2 s3 s4 s5) := by
    simp only [Target.intLimit] at short
    unfold $step
    repeat' (refine either ($Good s3 s5.length) ?_ ?_ <;> intro)
    all_goals simp only [$Good:ident]
    all_goals first
      | exact fun h => absurd h (by decide)
      | (intros; numbers; done)
      | (refine ⟨?_, ?_, ?_, ?_, trivial, ?_⟩ <;> numbers; done)

  theorem $ends (s : Text) (off till : Int) (fuel : Nat) (short : s.length < Target.intLimit)
      (low : 0 ≤ off) (mid : off ≤ till) (high : till ≤ s.length) (enough : s.length < fuel) :
      ∃ r failed, $implementation s off till fuel = .done r failed ∧ (failed = false → r.length = 4) := by
    have loop : ∀ (fuel : Nat) (s0 s1 s2 s3 : Int) (s4 s5 : Text), s4.length = 4 → 0 ≤ s1 → s1 ≤ 3 → 0 ≤ s3 →
        s3 ≤ s5.length → s5.length < Target.intLimit → s5.length - s3 < fuel →
        ∃ r failed, $run s off till fuel s0 s1 s2 s3 s4 s5 = .done r failed ∧ (failed = false → r.length = 4) := by
      intro fuel
      induction fuel with
      | zero => intros; omega
      | succ fuel ih =>
        intro s0 s1 s2 s3 s4 s5 four h0 h1 h2 h3 h4 h5
        have good := $once s off till s0 s1 s2 s3 s4 s5 h4 four h0 h1 h2 h3
        rw [$run:ident]
        generalize $step s off till s0 s1 s2 s3 s4 s5 = state at good
        cases state with
        | done r failed => exact ⟨r, failed, rfl, good⟩
        | next t0 t1 t2 t3 t4 t5 =>
          obtain ⟨a, b, c, d, e, f⟩ := good
          exact ih _ _ _ _ _ _ a b c (by omega) (by omega) (by omega) (by omega)
        | _ => exact good.elim
    have size : ((s.take till.toNat).drop off.toNat).length ≤ s.length := by simp; omega
    rw [$implementation:ident, $entry:ident, if_pos (by omega), if_pos ⟨low, mid, high⟩]
    exact loop fuel 0 0 0 0 _ _ (by simp) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  )

fields_end Good4 once4 fields4 Callee0.Callee0.Step Callee0.Callee0.step Callee0.Callee0.run Callee0.Callee0.entry Callee0.Callee0.implementation

fields_end Good6 once6 fields6 Callee1.Callee4.Step Callee1.Callee4.step Callee1.Callee4.run Callee1.Callee4.entry Callee1.Callee4.implementation

-- parseGroup returns an error or the number of digits, which is at least 1 and
-- not more than the length of the text s.

def GoodGroup (s : Text) (s0 : Int) : Callee1.Callee3.Step → Prop
  | .done off _ failed => failed = false → 1 ≤ off ∧ off ≤ s.length
  | .next t0 _ => t0 = s0 + 1 ∧ s0 < s.length
  | _ => False

theorem group_once (whole s : Text) (s0 : Int) (s1 : BitVec 32) (short : s.length < Target.intLimit) (low : 0 ≤ s0) (high : s0 ≤ s.length) :
    GoodGroup s s0 (Callee1.Callee3.step whole s s0 s1) := by
  simp only [Target.intLimit] at short
  unfold Callee1.Callee3.step
  repeat' (refine either (GoodGroup s s0) ?_ ?_ <;> intro)
  all_goals simp only [GoodGroup]
  all_goals first
    | exact fun h => absurd h (by decide)
    | (intros; numbers; done)

theorem group (whole s : Text) (fuel : Nat) (short : s.length < Target.intLimit) (enough : s.length < fuel) :
    ∃ off acc failed, Callee1.Callee3.implementation whole s fuel = .done off acc failed ∧ (failed = false → 1 ≤ off ∧ off ≤ s.length) := by
  have loop : ∀ (fuel : Nat) (s0 : Int) (s1 : BitVec 32), 0 ≤ s0 → s0 ≤ s.length → s.length - s0 < fuel →
      ∃ off acc failed, Callee1.Callee3.run whole s fuel s0 s1 = .done off acc failed ∧ (failed = false → 1 ≤ off ∧ off ≤ s.length) := by
    intro fuel
    induction fuel with
    | zero => intros; omega
    | succ fuel ih =>
      intro s0 s1 low high enough
      have good := group_once whole s s0 s1 short low high
      rw [Callee1.Callee3.run]
      generalize Callee1.Callee3.step whole s s0 s1 = state at good
      cases state with
      | done off acc failed => exact ⟨off, acc, failed, rfl, good⟩
      | next t0 t1 =>
        obtain ⟨a, b⟩ := good
        exact ih _ _ (by omega) (by omega) (by omega)
      | _ => exact good.elim
  exact loop fuel 0 0 (by omega) (by omega) (by omega)

-- An IPv6 address from 16 bytes is valid, also with a zone.

theorem with_zone (a : GoRecords.Addr) (zone : Text) (h : a.f_z.f_made = true) :
    (Callee1.Callee5.Callee1.implementation a zone).f_z.f_made = true := by
  unfold Callee1.Callee5.Callee1.implementation
  repeat' split
  all_goals first | rfl | exact h

theorem word (x : GoRecords.bigEndian) (b : Text) (h : 8 ≤ b.length) : ∃ n, Callee1.Callee5.Callee0.Callee0.implementation x b = .done n := by
  unfold Callee1.Callee5.Callee0.Callee0.implementation
  repeat rw [if_pos (by omega)]
  exact ⟨_, rfl⟩

theorem from16 (b : Text) (h : b.length = 16) :
    ∃ a, Callee1.Callee5.Callee0.implementation b = .done a ∧ a.f_z.f_made = true := by
  obtain ⟨x, e⟩ := word .mk ((b.take (Int.toNat 8)).drop (Int.toNat 0)) (by simp; omega)
  obtain ⟨y, f⟩ := word .mk ((b.take (Int.toNat (b.length : Int))).drop (Int.toNat 8)) (by simp; omega)
  unfold Callee1.Callee5.Callee0.implementation
  rw [if_pos (by omega), e]
  simp only [Vergo.Outcome.bind]
  rw [if_pos (by omega), f]
  exact ⟨_, rfl, rfl⟩

-- finishIPv6 returns for 16 bytes, if the ellipsis is not after the position i.
-- With n = 16 - i, its first loop moves the bytes from the ellipsis on by n
-- places, and its second loop clears n bytes.

def Answer (a : GoRecords.Addr) (failed : Bool) : Prop := a.f_z.f_made = !failed

-- How many steps are left at most.
def left5 (i ellipsis : Int) (second : Bool) (at_ : Int) : Int :=
  if second then ellipsis + (16 - i) - at_ else at_ - ellipsis + 1 + (16 - i) + 1

def Inside5 (i ellipsis : Int) (second : Bool) (at_ : Int) (ip : Text) (n : Int) : Prop :=
  0 ≤ ellipsis ∧ ellipsis ≤ i ∧ i < 16 ∧ ip.length = 16 ∧ n = 16 - i ∧ ellipsis - 1 ≤ at_ ∧ (second = false → at_ < i) ∧ (second = true → ellipsis ≤ at_ ∧ at_ ≤ ellipsis + n)

def Good5 (i ellipsis before : Int) : Callee1.Callee5.Step → Prop
  | .done a failed => Answer a failed
  | .next t0 t1 t2 t3 => Inside5 i ellipsis t0 t1 t2 t3 ∧ left5 i ellipsis t0 t1 < before
  | _ => False

theorem finished (i ellipsis before : Int) (ip zone : Text) (h : ip.length = 16) :
    Good5 i ellipsis before (Vergo.Outcome.bindOr (Callee1.Callee5.Callee0.implementation ip)
      (fun a => .done (Callee1.Callee5.Callee1.implementation a zone) false) .panic) := by
  obtain ⟨a, e, made⟩ := from16 ip h
  rw [e]
  exact with_zone a zone made

theorem once5 (whole s zone given : Text) (i ellipsis : Int) (s0 : Bool) (s1 : Int) (s2 : Text) (s3 : Int)
    (inside : Inside5 i ellipsis s0 s1 s2 s3) :
    Good5 i ellipsis (left5 i ellipsis s0 s1) (Callee1.Callee5.step whole s zone given i ellipsis s0 s1 s2 s3) := by
  obtain ⟨_, h1, h2, a, b, c, d, e⟩ := inside
  unfold Callee1.Callee5.step
  cases s0
  all_goals
    simp only [forall_const, Bool.false_eq_true, false_implies, reduceCtorEq] at d e
    repeat' (refine either (Good5 i ellipsis _) ?_ ?_ <;> intro)
  all_goals first
    | contradiction
    | exact finished _ _ _ _ _ a
    | (exfalso; numbers; done)
    | (simp only [Good5, Inside5, left5, Bool.false_eq_true, if_true, if_false, false_implies, true_implies, reduceCtorEq, true_and, and_true]
       numbers
       done)

theorem finish (whole s zone given : Text) (i ellipsis : Int) (fuel : Nat) (bytes : given.length = 16)
    (h1 : ellipsis ≤ i) (h2 : 0 ≤ i) (h3 : i ≤ 16) (enough : 100 ≤ fuel) :
    ∃ a failed, Callee1.Callee5.implementation whole s zone given i ellipsis fuel = .done a failed ∧ Answer a failed := by
  have loop : ∀ (fuel : Nat) (s0 : Bool) (s1 : Int) (s2 : Text) (s3 : Int), Inside5 i ellipsis s0 s1 s2 s3 →
      left5 i ellipsis s0 s1 < fuel →
      ∃ a failed, Callee1.Callee5.run whole s zone given i ellipsis fuel s0 s1 s2 s3 = .done a failed ∧ Answer a failed := by
    intro fuel
    induction fuel with
    | zero =>
      intro s0 s1 s2 s3 ⟨_, _, _, _, _, c, d, e⟩ enough
      cases s0 <;> simp [left5] at enough d e <;> omega
    | succ fuel ih =>
      intro s0 s1 s2 s3 inside enough
      have good := once5 whole s zone given i ellipsis s0 s1 s2 s3 inside
      rw [Callee1.Callee5.run]
      generalize Callee1.Callee5.step whole s zone given i ellipsis s0 s1 s2 s3 = state at good
      cases state with
      | done a failed => exact ⟨a, failed, rfl, good⟩
      | next t0 t1 t2 t3 => exact ih _ _ _ _ good.1 (by have := good.2; omega)
      | _ => exact good.elim
  have first : Good5 i ellipsis 100 (Callee1.Callee5.entry whole s zone given i ellipsis) := by
    unfold Callee1.Callee5.entry
    repeat' (refine either (Good5 i ellipsis _) ?_ ?_ <;> intro)
    all_goals first
      | exact finished _ _ _ _ _ bytes
      | exact (rfl : _ = _)
      | (simp only [Good5, Inside5, left5, Bool.false_eq_true, if_false, true_implies, false_implies, List.nil_append]
         numbers
         done)
  rw [Callee1.Callee5.implementation]
  generalize Callee1.Callee5.entry whole s zone given i ellipsis = state at first
  cases state with
  | done a failed => exact ⟨a, failed, rfl, first⟩
  | next t0 t1 t2 t3 => exact loop fuel _ _ _ _ first.1 (by have := first.2; omega)
  | _ => exact first.elim

-- parseIPv6 has the rest of the text in s1, the position i in s2, the ellipsis in
-- s3, the zone in s5 and the 16 bytes in s6. If s0 is true, it copies the four
-- bytes s7 of an IPv4 address at the end, and s4 counts them.

def left1 (copies : Bool) (i j : Int) : Int := if copies then 4 - j else 21 - i

-- The text and the zone, with a % between them, are parts of the whole text.
def Fits (whole s zone : Text) : Prop :=
  zone.length = 0 ∧ s.length ≤ whole.length ∨ s.length + zone.length + 1 ≤ whole.length

def Inside1 (whole : Text) (copies : Bool) (s : Text) (i ellipsis j : Int) (zone ip fields : Text) : Prop :=
  ip.length = 16 ∧ 0 ≤ i ∧ -1 ≤ ellipsis ∧ ellipsis ≤ i ∧
    (copies = false → i ≤ 16 ∧ i % 2 = 0 ∧ Fits whole s zone) ∧
    (copies = true → i + 4 ≤ 16 ∧ 0 ≤ j ∧ j < 4 ∧ fields.length = 4)

def Good1 (whole : Text) (before : Int) : Callee1.Step → Prop
  | .done a failed => Answer a failed
  | .next t0 t1 t2 t3 t4 t5 t6 t7 => Inside1 whole t0 t1 t2 t3 t4 t5 t6 t7 ∧ left1 t0 t2 t4 < before
  | _ => False

theorem then_finish (whole s zone given : Text) (i ellipsis before : Int) (fuel : Nat) (enough : 100 ≤ fuel) (bytes : given.length = 16)
    (h1 : ellipsis ≤ i) (h2 : 0 ≤ i) (h3 : i ≤ 16) :
    Good1 whole before (Vergo.Run.bind (Callee1.ran5 (Callee1.Callee5.implementation whole s zone given i ellipsis fuel))
      (fun x => .done x.1 x.2) .panic .exhausted) := by
  obtain ⟨a, failed, e, good⟩ := finish whole s zone given i ellipsis fuel bytes h1 h2 h3 enough
  rw [e]
  exact good

theorem then_group (whole s : Text) (before : Int) (fuel : Nat) (rest : Int × BitVec 32 × Bool → Callee1.Step)
    (short : s.length < Target.intLimit) (enough : s.length < fuel)
    (good : ∀ off acc, 1 ≤ off → off ≤ (s.length : Int) → Good1 whole before (rest (off, acc, false))) :
    Good1 whole before (Vergo.Run.bind (Callee1.ran3 (Callee1.Callee3.implementation whole s fuel))
      (fun x => if x.2.2 ≠ false then .done ⟨⟨0, 0⟩, ⟨false, ⟨false, []⟩⟩⟩ x.2.2 else rest x) .panic .exhausted) := by
  obtain ⟨off, acc, failed, e, h⟩ := group whole s fuel short enough
  rw [e]
  cases failed
  · exact good off acc (h rfl).1 (h rfl).2
  · exact (rfl : _ = _)

theorem then_fields (whole : Text) (off till before : Int) (fuel : Nat) (rest : Text × Bool → Callee1.Step)
    (short : whole.length < Target.intLimit) (enough : whole.length < fuel) (low : 0 ≤ off) (mid : off ≤ till) (high : till ≤ whole.length)
    (good : ∀ fields, fields.length = 4 → Good1 whole before (rest (fields, false))) :
    Good1 whole before (Vergo.Run.bind (Callee1.ran4 (Callee1.Callee4.implementation whole off till fuel))
      (fun x => if x.2 ≠ false then .done ⟨⟨0, 0⟩, ⟨false, ⟨false, []⟩⟩⟩ x.2 else rest x) .panic .exhausted) := by
  obtain ⟨fields, failed, e, h⟩ := fields6 whole off till fuel short low mid high enough
  rw [e]
  cases failed
  · exact good fields (h rfl)
  · exact (rfl : _ = _)

set_option maxHeartbeats 2000000 in
theorem once1 (whole : Text) (budget : Nat) (s0 : Bool) (s1 : Text) (s2 s3 s4 : Int) (s5 s6 s7 : Text)
    (short : whole.length < Target.intLimit) (enough : whole.length + 100 ≤ budget) (inside : Inside1 whole s0 s1 s2 s3 s4 s5 s6 s7) :
    Good1 whole (left1 s0 s2 s4) (Callee1.step whole budget s0 s1 s2 s3 s4 s5 s6 s7) := by
  obtain ⟨a, b, c, d, e, f⟩ := inside
  have short' := short
  simp only [Target.intLimit] at short'
  unfold Callee1.step
  cases s0
  all_goals
    simp only [forall_const, Bool.false_eq_true, false_implies, reduceCtorEq, Fits] at e f
    repeat' with_reducible first
      | (refine either (Good1 whole _) ?_ ?_ <;> intro)
      | (refine then_group _ _ _ _ _ ?_ ?_ ?_; rotate_left 2; intro _ _ _ _; dsimp only)
      | (refine then_fields _ _ _ _ _ _ short ?_ ?_ ?_ ?_ ?_; rotate_left 4; intro _ _; dsimp only)
      | refine then_finish _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | contradiction
    | (exact (rfl : _ = _))
    | (numbers; done)
    | (simp only [Good1, Inside1, left1, Fits, Bool.false_eq_true, if_true, if_false, false_implies, true_implies, reduceCtorEq]
       numbers
       done)

theorem first1 (whole : Text) (budget : Nat) (short : whole.length < Target.intLimit) : Good1 whole 100 (Callee1.entry whole budget) := by
  have place := Vergo.indexByte_spec whole 37
  have position : Callee1.Callee0.implementation whole 37 = -1 ∨
      0 ≤ Callee1.Callee0.implementation whole 37 ∧ Callee1.Callee0.implementation whole 37 < whole.length := by
    unfold Callee1.Callee0.implementation Callee1.Callee0.Callee0.implementation
    rcases place with ⟨e, _⟩ | ⟨i, e, h, _⟩ <;> rw [e] <;> omega
  simp only [Target.intLimit] at short
  unfold Callee1.entry
  generalize Callee1.Callee0.implementation whole 37 = i at position
  have sixteen : (List.replicate (Int.toNat 16) 0 : Text).length = 16 := rfl
  repeat' (refine either (Good1 whole _) ?_ ?_ <;> intro)
  all_goals first
    | contradiction
    | (exact (rfl : _ = _))
    | exact with_zone _ _ rfl
    | (numbers; done)
    | (simp only [Good1, Inside1, left1, Fits, Bool.false_eq_true, if_false, true_implies, false_implies, sixteen]
       numbers
       done)

theorem parse6 (whole : Text) (fuel : Nat) (short : whole.length < Target.intLimit) (enough : whole.length + 100 ≤ fuel) :
    ∃ a failed, Callee1.implementation whole fuel = .done a failed ∧ Answer a failed := by
  have loop : ∀ (left : Nat) (s0 : Bool) (s1 : Text) (s2 s3 s4 : Int) (s5 s6 s7 : Text), Inside1 whole s0 s1 s2 s3 s4 s5 s6 s7 →
      left1 s0 s2 s4 < left →
      ∃ a failed, Callee1.run whole fuel left s0 s1 s2 s3 s4 s5 s6 s7 = .done a failed ∧ Answer a failed := by
    intro left
    induction left with
    | zero =>
      intro s0 s1 s2 s3 s4 s5 s6 s7 ⟨_, _, _, _, e, f⟩ more
      cases s0 <;> simp [left1] at more e f <;> omega
    | succ left ih =>
      intro s0 s1 s2 s3 s4 s5 s6 s7 inside more
      have good := once1 whole fuel s0 s1 s2 s3 s4 s5 s6 s7 short enough inside
      rw [Callee1.run]
      generalize Callee1.step whole fuel s0 s1 s2 s3 s4 s5 s6 s7 = state at good
      cases state with
      | done a failed => exact ⟨a, failed, rfl, good⟩
      | next t0 t1 t2 t3 t4 t5 t6 t7 => exact ih _ _ _ _ _ _ _ _ good.1 (by have := good.2; omega)
      | _ => exact good.elim
  have first := first1 whole fuel short
  rw [Callee1.implementation]
  generalize Callee1.entry whole fuel = state at first
  cases state with
  | done a failed => exact ⟨a, failed, rfl, first⟩
  | next t0 t1 t2 t3 t4 t5 t6 t7 => exact loop fuel _ _ _ _ _ _ _ _ first.1 (by have := first.2; omega)
  | _ => exact first.elim

-- parseIPv4

theorem parse4 (s : Text) (fuel : Nat) (short : s.length < Target.intLimit) (enough : s.length < fuel) :
    ∃ a failed, Callee0.implementation s fuel = .done a failed ∧ Answer a failed := by
  obtain ⟨fields, failed, e, h⟩ := fields4 s 0 s.length fuel short (by omega) (by omega) (by omega) enough
  rw [Callee0.implementation, e]
  cases failed
  · have four := h rfl
    simp only [Callee0.ran0, Vergo.Run.bind, ne_eq, not_true_eq_false, if_false]
    unfold Callee0.Callee1.implementation
    repeat rw [if_pos (by omega)]
    exact ⟨_, _, rfl, rfl⟩
  · exact ⟨_, _, rfl, rfl⟩

-- ParseAddr looks for the first of three characters.
theorem proved : Contract := by
  intro s short
  refine ⟨s.length + 100, fun fuel enough => ?_⟩
  have limit := short
  simp only [Target.intLimit] at limit
  obtain ⟨a4, f4, e4, h4⟩ := parse4 s fuel short (by omega)
  obtain ⟨a6, f6, e6, h6⟩ := parse6 s fuel short enough
  have loop : ∀ (left : Nat) (i : Int), 0 ≤ i → i ≤ s.length → s.length - i < left →
      ∃ a failed, run s fuel left i = .done a failed ∧ Answer a failed := by
    intro left
    induction left with
    | zero => intros; omega
    | succ left ih =>
      intro i low high more
      rw [run, step, e4, e6]
      by_cases inside : i < s.length
      · simp (disch := omega) only [small64, small32, if_pos inside, if_pos (And.intro low inside)]
        by_cases dot : (s[i.toNat]?).getD 0 = 46
        · rw [if_pos dot]; exact ⟨a4, f4, rfl, h4⟩
        by_cases colon : (s[i.toNat]?).getD 0 = 58
        · rw [if_neg dot, if_pos colon]; exact ⟨a6, f6, rfl, h6⟩
        by_cases percent : (s[i.toNat]?).getD 0 = 37
        · rw [if_neg dot, if_neg colon, if_pos percent]; exact ⟨_, _, rfl, rfl⟩
        rw [if_neg dot, if_neg colon, if_neg percent]
        exact ih _ (by omega) (by omega) (by omega)
      · rw [if_neg inside]
        exact ⟨_, _, rfl, rfl⟩
  exact loop fuel 0 (by omega) (by omega) (by omega)
