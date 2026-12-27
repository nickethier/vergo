/- url.Parse ends without a panic, for the copy NS of it in a model, and returns either
   nil and an error, or a URL and no error. prove_address.go puts the name of the copy in
   place of NS, and puts this text in a namespace of its own. Text between "--[ NAME: a b"
   and "--]" is there once for each word after the colon, in place of NAME. -/
open Lean Meta Elab Tactic RuleArithmetic RuleText

/-- With enough fuel, `e` always ends with one result that has the property `Q`. -/
def Done {R S : Type} (mk : R → S) (Q : R → Prop) (N : Nat) (e : Nat → S) : Prop := ∃ r, Q r ∧ ∀ f, N ≤ f → e f = mk r

section
variable {R S A C : Type} {mk : R → S} {Q : R → Prop} {N : Nat}

theorem leaf {x : S} (r : R) (h : Q r) (same : x = mk r) : Done mk Q N (fun _ => x) := ⟨r, h, fun _ _ => same⟩
theorem leaf₂ {A B : Type} {mk : A → B → S} {Q : A × B → Prop} {a : A} {b : B} (h : Q (a, b)) : Done (fun r : A × B => mk r.1 r.2) Q N (fun _ => mk a b) := ⟨(a, b), h, fun _ _ => rfl⟩
theorem leaf₃ {A B C : Type} {mk : A → B → C → S} {Q : A × B × C → Prop} {a : A} {b : B} {c : C} (h : Q (a, b, c)) :
    Done (fun r : A × B × C => mk r.1 r.2.1 r.2.2) Q N (fun _ => mk a b c) := ⟨(a, b, c), h, fun _ _ => rfl⟩
theorem never {e : Nat → S} (h : False) : Done mk Q N e := h.elim
theorem each {c : Prop} {d : Decidable c} {a b : Nat → S} (yes : c → Done mk Q N a) (no : ¬ c → Done mk Q N b) :
    Done mk Q N (fun f => @ite S c d (a f) (b f)) := by
  by_cases h : c
  · obtain ⟨r, q, e⟩ := yes h; exact ⟨r, q, fun f hf => by simp only []; rw [if_pos h]; exact e f hf⟩
  · obtain ⟨r, q, e⟩ := no h; exact ⟨r, q, fun f hf => by simp only []; rw [if_neg h]; exact e f hf⟩
theorem call {g : Nat → C} {ran : C → Vergo.Run A} {mk' : A → C} {Q' : A → Prop} {k : A → Nat → S} {p x : S} (h : Done mk' Q' N g) (conv : ∀ r, ran (mk' r) = .done r)
    (go : ∀ r, Q' r → Done mk Q N (k r)) : Done mk Q N (fun f => Vergo.Run.bind (ran (g f)) (fun r => k r f) p x) := by
  obtain ⟨r, q, e⟩ := h
  obtain ⟨r', q', e'⟩ := go r q
  refine ⟨r', q', fun f hf => ?_⟩
  simp only []; rw [e f hf, conv]; exact e' f hf
theorem check {o : Vergo.Outcome A} {Q' : A → Prop} {k : A → Nat → S} {p : S} (h : ∃ r, Q' r ∧ o = .done r)
    (go : ∀ r, Q' r → Done mk Q N (k r)) : Done mk Q N (fun f => Vergo.Outcome.bindOr o (fun r => k r f) p) := by
  obtain ⟨r, q, e⟩ := h
  obtain ⟨r', q', e'⟩ := go r q
  exact ⟨r', q', fun f hf => by rw [e]; exact e' f hf⟩

/-- What a pass of a loop does. `I left a` says that the loop is at `a` and has at most `left` more passes. -/
def Goes (mk : R → S) (Q : R → Prop) (next : A → S) (I : Nat → A → Prop) (left : Nat) (o : S) : Prop :=
  (∃ r, Q r ∧ o = mk r) ∨ ∃ left' a, left' < left ∧ I left' a ∧ o = next a
theorem each_pass {next : A → S} {I : Nat → A → Prop} {left : Nat} {c : Prop} {d : Decidable c} {a b : S} (yes : c → Goes mk Q next I left a) (no : ¬ c → Goes mk Q next I left b) :
    Goes mk Q next I left (@ite S c d a b) := by
  by_cases h : c
  · rw [if_pos h]; exact yes h
  · rw [if_neg h]; exact no h

theorem loop {next : A → S} {step : A → S} {run : Nat → A → S} {I : Nat → A → Prop} (visit : ∀ left a, I left a → Goes mk Q next I left (step a))
    (goes : ∀ f a b, step a = next b → run (f + 1) a = run f b) (ends : ∀ f a r, step a = mk r → run (f + 1) a = mk r) (left : Nat) (a : A) (h : I left a) :
    ∃ r, Q r ∧ ∀ f, left < f → run f a = mk r := by
  induction left using Nat.strongRecOn generalizing a with
  | ind left ih =>
    rcases visit left a h with ⟨r, q, e⟩ | ⟨left', b, less, inv, e⟩
    · refine ⟨r, q, fun f hf => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      exact ends _ _ _ e
    · obtain ⟨r, q, go⟩ := ih left' less b inv
      refine ⟨r, q, fun f hf => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      rw [goes _ _ _ e]; exact go f (by omega)
end

theorem wrap (x : Int) (h : -9223372036854775808 ≤ x ∧ x < 9223372036854775808) : (BitVec.ofInt 64 x).toInt = x := RuleSplit.wrap x h

/-- An int that a model calculates, if it is small. -/
syntax "bounds" : tactic
macro_rules | `(tactic| bounds) => `(tactic| first
  | omega
  | (simp (disch := omega) only [wrap, List.length_drop, List.length_take, List.length_append, List.length_cons, List.length_nil, Int.toNat_natCast, Int.toNat_zero, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at *
     omega))

/-! ### Its loops -/

/-- The loop over the bytes of a text. -/
def At (s : Text) (left : Nat) (i : Int) : Prop := 0 ≤ i ∧ left = (s.length - i.toNat : Nat)

theorem control (s : Text) {N : Nat} (size : s.length < 72057594037927936) (enough : s.length < N) :
    Done NS.Callee1.Callee0.Step.done (fun _ => True) N (fun f => NS.Callee1.Callee0.implementation s f) := by
  obtain ⟨r, q, go⟩ := loop (mk := NS.Callee1.Callee0.Step.done) (Q := fun _ => True) (next := NS.Callee1.Callee0.Step.next) (step := NS.Callee1.Callee0.step s) (run := NS.Callee1.Callee0.run s) (I := At s)
    (by
      intro left i h
      obtain ⟨h0, h⟩ := h
      unfold NS.Callee1.Callee0.step
      refine each_pass (fun more => ?_) (fun _ => .inl ⟨_, trivial, rfl⟩)
      rw [if_pos (by omega), wrap _ (by omega)]
      have on : Goes NS.Callee1.Callee0.Step.done (fun _ => True) NS.Callee1.Callee0.Step.next (At s) left (.next (1 + i)) := .inr ⟨left - 1, _, by omega, ⟨by omega, by omega⟩, rfl⟩
      repeat' refine each_pass (fun _ => ?_) (fun _ => ?_)
      all_goals first | exact on | exact .inl ⟨_, trivial, rfl⟩)
    (by intro f a b h; rw [NS.Callee1.Callee0.run, h]) (by intro f a r h; rw [NS.Callee1.Callee0.run, h]) s.length 0 ⟨by omega, by simp⟩
  exact ⟨r, q, fun f hf => go f (by omega)⟩

theorem scheme (s : Text) {N : Nat} (size : s.length < 72057594037927936) (enough : s.length < N) :
    Done (fun r : Text × Text × GoRecords.Error => NS.Callee1.Callee1.Step.done r.1 r.2.1 r.2.2) (fun r => r.1.length ≤ s.length ∧ r.2.1.length ≤ s.length) N (fun f => NS.Callee1.Callee1.implementation s f) := by
  obtain ⟨r, q, go⟩ := loop (mk := fun r : Text × Text × GoRecords.Error => NS.Callee1.Callee1.Step.done r.1 r.2.1 r.2.2) (Q := fun r => r.1.length ≤ s.length ∧ r.2.1.length ≤ s.length)
      (next := NS.Callee1.Callee1.Step.next) (step := NS.Callee1.Callee1.step s) (run := NS.Callee1.Callee1.run s) (I := At s)
    (by
      intro left i h
      obtain ⟨h0, h⟩ := h
      unfold NS.Callee1.Callee1.step
      refine each_pass (fun more => ?_) (fun _ => .inl ⟨(_, _, _), ⟨Nat.zero_le _, Nat.le_refl _⟩, rfl⟩)
      rw [if_pos (by omega), wrap _ (by omega)]
      simp only [eq_true (show 0 ≤ 0 ∧ 0 ≤ i ∧ i ≤ (s.length : Int) by omega), eq_true (show 0 ≤ 1 + i ∧ 1 + i ≤ (s.length : Int) ∧ (s.length : Int) ≤ s.length by omega), if_true]
      generalize (s[i.toNat]?).getD 0 = c
      have on : Goes (fun r : Text × Text × GoRecords.Error => NS.Callee1.Callee1.Step.done r.1 r.2.1 r.2.2) (fun r => r.1.length ≤ s.length ∧ r.2.1.length ≤ s.length)
        NS.Callee1.Callee1.Step.next (At s) left (.next (1 + i)) := .inr ⟨left - 1, _, by omega, ⟨by omega, by omega⟩, rfl⟩
      repeat' first
        | exact on
        | exact .inl ⟨(_, _, _), ⟨by simp only [List.length_take, List.length_nil]; omega, by simp only [List.length_drop, List.length_take, List.length_nil]; omega⟩, rfl⟩
        | refine each_pass (fun _ => ?_) (fun _ => ?_))
    (by intro f a b h; rw [NS.Callee1.Callee1.run, h]) (by intro f a r h; rw [NS.Callee1.Callee1.run, h]) s.length 0 ⟨by omega, by simp⟩
  exact ⟨r, q, fun f hf => go f (by omega)⟩

/-- What a search from the end finds. -/
def Last (s : Text) (c : BitVec 8) (i : Int) : Prop :=
  -1 ≤ i ∧ i < s.length ∧ (0 ≤ i → (s[i.toNat]?).getD 0 = c) ∧ (i < 0 → ∀ j : Int, 0 ≤ j → j < s.length → (s[j.toNat]?).getD 0 ≠ c)

--[ LAST: Callee1.Callee6.Callee2.Callee0.Callee0 Callee1.Callee6.Callee2.Callee1.Callee0.Callee0 Callee1.Callee6.Callee2.Callee1.Callee1.Callee0 Callee1.Callee6.Callee2.Callee1.Callee6.Callee0
theorem NS.LAST.last (s : Text) (c : BitVec 8) {N : Nat} (size : s.length < 72057594037927936) (enough : s.length < N) :
    Done NS.LAST.Step.done (Last s c) N (fun f => NS.LAST.implementation s c f) := by
  obtain ⟨r, q, go⟩ := loop (mk := NS.LAST.Step.done) (Q := Last s c) (next := NS.LAST.Step.next) (step := NS.LAST.step s c) (run := NS.LAST.run s c)
      (I := fun left i => -1 ≤ i ∧ i < s.length ∧ left = (i + 1).toNat ∧ ∀ j : Int, i < j → j < s.length → (s[j.toNat]?).getD 0 ≠ c)
    (by
      intro left i h
      obtain ⟨h0, h1, h, seen⟩ := h
      unfold NS.LAST.step
      refine each_pass (fun more => ?_) (fun _ => .inl ⟨_, ⟨by omega, by omega, by omega, fun _ j _ hj => seen j (by omega) hj⟩, rfl⟩)
      rw [if_pos (by omega), wrap _ (by omega)]
      refine each_pass (fun found => .inl ⟨_, ⟨h0, h1, fun _ => found.symm, by omega⟩, rfl⟩) (fun other => .inr ⟨left - 1, i - 1, by omega, ⟨by omega, by omega, by omega, fun j lo hj => ?_⟩, rfl⟩)
      by_cases same : j = i
      · exact same ▸ Ne.symm other
      · exact seen j (by omega) hj)
    (by intro f a b h; rw [NS.LAST.run, h]) (by intro f a r h; rw [NS.LAST.run, h]) s.length (s.length - 1) ⟨by omega, by omega, by omega, by omega⟩
  refine ⟨r, q, fun f hf => ?_⟩
  show NS.LAST.run s c f _ = _
  rw [wrap _ (by omega)]; exact go f (by omega)
--]

theorem later (s : Text) (i : Int) (h : 0 ≤ i ∧ i < s.length) : i + 1 ≤ Vergo.nextOffset s i ∧ Vergo.nextOffset s i ≤ i + 4 := by
  have e : Vergo.nextOffset s i = RuleText.nextOffset s i := rfl
  have := RuleRune.decode_size (s.drop i.toNat) (by rw [List.length_drop]; omega)
  rw [e, RuleText.nextOffset, if_neg (by omega)]
  omega

theorem port (s : Text) {N : Nat} (size : s.length < 72057594037927936) (enough : s.length < N) :
    Done NS.Callee1.Callee6.Callee2.Callee1.Callee2.Step.done (fun _ => True) N (fun f => NS.Callee1.Callee6.Callee2.Callee1.Callee2.implementation s f) := by
  unfold NS.Callee1.Callee6.Callee2.Callee1.Callee2.implementation NS.Callee1.Callee6.Callee2.Callee1.Callee2.entry
  by_cases none : s = []
  · simp only [eq_true none, if_true]; exact ⟨_, trivial, fun _ _ => rfl⟩
  have pos := List.length_pos_iff.mpr none
  simp only [eq_false none, if_false, eq_true (show 0 ≤ 0 ∧ 0 < (s.length : Int) by omega), eq_true (show 0 ≤ 1 ∧ 1 ≤ (s.length : Int) ∧ (s.length : Int) ≤ s.length by omega), if_true]
  by_cases colon : (s[(Int.toNat 0)]?).getD 0 ≠ 58
  · simp only [if_pos colon]; exact ⟨_, trivial, fun _ _ => rfl⟩
  simp only [if_neg colon]
  generalize ht : (s.take (Int.toNat (s.length : Int))).drop (Int.toNat 1) = t
  have tl : t.length ≤ s.length := by rw [← ht]; simp only [List.length_drop, List.length_take]; omega
  obtain ⟨r, q, go⟩ := loop (mk := NS.Callee1.Callee6.Callee2.Callee1.Callee2.Step.done) (Q := fun _ => True) (next := fun a : Text × Int => NS.Callee1.Callee6.Callee2.Callee1.Callee2.Step.next a.1 a.2)
      (step := fun a => NS.Callee1.Callee6.Callee2.Callee1.Callee2.step s a.1 a.2) (run := fun f a => NS.Callee1.Callee6.Callee2.Callee1.Callee2.run s f a.1 a.2)
      (I := fun left a => a.1.length ≤ s.length ∧ At a.1 left a.2)
    (by
      intro left ⟨t, i⟩ ⟨tl, h0, h⟩
      simp only [] at tl h0 h ⊢
      unfold NS.Callee1.Callee6.Callee2.Callee1.Callee2.step
      refine each_pass (fun more => ?_) (fun _ => .inl ⟨_, trivial, rfl⟩)
      have ⟨l1, _⟩ := later t i ⟨h0, more⟩
      repeat' refine each_pass (fun _ => .inl ⟨_, trivial, rfl⟩) (fun _ => ?_)
      have a : At t (t.length - (Vergo.nextOffset t i).toNat) (Vergo.nextOffset t i) := ⟨by omega, rfl⟩
      exact .inr ⟨t.length - (Vergo.nextOffset t i).toNat, (t, _), by omega, ⟨tl, a⟩, rfl⟩)
    (by intro f a b h; simp only [] at h ⊢; rw [NS.Callee1.Callee6.Callee2.Callee1.Callee2.run, h]) (by intro f a r h; simp only [] at h ⊢; rw [NS.Callee1.Callee6.Callee2.Callee1.Callee2.run, h])
    t.length (t, 0) ⟨tl, by simp only []; omega, by simp⟩
  exact ⟨r, q, fun f hf => go f (by omega)⟩

theorem user (s : Text) {N : Nat} (size : s.length < 72057594037927936) (enough : s.length < N) :
    Done NS.Callee1.Callee6.Callee2.Callee2.Step.done (fun _ => True) N (fun f => NS.Callee1.Callee6.Callee2.Callee2.implementation s f) := by
  obtain ⟨r, q, go⟩ := loop (mk := NS.Callee1.Callee6.Callee2.Callee2.Step.done) (Q := fun _ => True) (next := NS.Callee1.Callee6.Callee2.Callee2.Step.next)
      (step := NS.Callee1.Callee6.Callee2.Callee2.step s) (run := NS.Callee1.Callee6.Callee2.Callee2.run s) (I := At s)
    (by
      intro left i ⟨h0, h⟩
      unfold NS.Callee1.Callee6.Callee2.Callee2.step
      refine each_pass (fun more => ?_) (fun _ => .inl ⟨_, trivial, rfl⟩)
      have ⟨l1, _⟩ := later s i ⟨h0, more⟩
      have on : Goes NS.Callee1.Callee6.Callee2.Callee2.Step.done (fun _ => True) NS.Callee1.Callee6.Callee2.Callee2.Step.next (At s) left (.next (Vergo.nextOffset s i)) :=
        .inr ⟨s.length - (Vergo.nextOffset s i).toNat, _, by omega, ⟨by omega, rfl⟩, rfl⟩
      have stop (b : Bool) : Goes NS.Callee1.Callee6.Callee2.Callee2.Step.done (fun _ => True) NS.Callee1.Callee6.Callee2.Callee2.Step.next (At s) left (.done b) := .inl ⟨_, trivial, rfl⟩
      generalize NS.Callee1.Callee6.Callee2.Callee2.Step.next (Vergo.nextOffset s i) = x at on ⊢
      generalize Vergo.runeAt s i = c
      repeat' first | exact on | exact stop _ | refine each_pass (fun _ => ?_) (fun _ => ?_))
    (by intro f a b h; rw [NS.Callee1.Callee6.Callee2.Callee2.run, h]) (by intro f a r h; rw [NS.Callee1.Callee6.Callee2.Callee2.run, h]) s.length 0 ⟨by omega, by simp⟩
  exact ⟨r, q, fun f hf => go f (by omega)⟩

/-! ### Searches, cuts and unescape -/

/-- What a search for a byte finds. -/
def Found (s : Text) (c : BitVec 8) (i : Int) : Prop := -1 ≤ i ∧ i < s.length ∧ (0 ≤ i → (s[i.toNat]?).getD 0 = c)
theorem index_known (s : Text) (c : BitVec 8) : Found s c (Vergo.indexByte s c) := by
  unfold Found
  rcases Vergo.indexByte_spec s c with ⟨e, _⟩ | ⟨i, e, l, _, _, w⟩ <;> rw [e]
  · exact ⟨by omega, by omega, fun h => by omega⟩
  · refine ⟨by omega, by omega, fun _ => ?_⟩
    have a : (s.take i).length = i := by rw [List.length_take]; omega
    have : s[i]? = some c := by
      conv => lhs; rw [← w]
      rw [List.getElem?_append_right (by omega), a, Nat.sub_self]; rfl
    rw [Int.toNat_natCast, this]; rfl
/-- Go 1.27 first asks if the text is this byte. Go 1.26 does not. -/
theorem index_known' (s : Text) (c : BitVec 8) : Found s c (if [c] = s then 0 else Vergo.indexByte s c) := by
  rw [Vergo.indexByte_self]; exact index_known s c
macro "byte_found" : tactic => `(tactic| first | exact index_known _ _ | exact index_known' _ _)

--[ CUT: Callee0 Callee1.Callee7 Callee1.Callee9 Callee1.Callee6.Callee2.Callee4
theorem NS.CUT.parts (s : Text) (size : s.length < 72057594037927936) :
    ∃ r : Text × Text × Bool, (r.1.length ≤ s.length ∧ r.2.1.length ≤ s.length) ∧ NS.CUT.implementation s = .done r := by
  obtain ⟨_, i0, i1, _⟩ : ∃ c, Found s c (NS.CUT.Callee0.Callee0.implementation s) := ⟨_, by byte_found⟩
  unfold NS.CUT.implementation NS.CUT.Callee0.implementation
  generalize NS.CUT.Callee0.Callee0.implementation s = i at i0 i1 ⊢
  by_cases h : i ≥ 0
  · rw [if_pos h, if_pos (by omega), wrap _ (by omega), if_pos (by omega)]
    exact ⟨_, ⟨by simp only [List.length_drop, List.length_take]; omega, by simp only [List.length_drop, List.length_take]; omega⟩, rfl⟩
  · rw [if_neg h]; exact ⟨_, ⟨Nat.le_refl _, Nat.zero_le _⟩, rfl⟩
--]

--[ STARTS: Callee1.Callee5 Callee1.Callee6.Callee0
theorem NS.STARTS.tells (s t : Text) : ∃ b : Bool, b = decide (t <+: s) ∧ NS.STARTS.implementation s t = .done b := by
  refine ⟨_, rfl, ?_⟩
  unfold NS.STARTS.implementation NS.STARTS.Callee0.implementation
  by_cases h : (s.length : Int) ≥ (t.length : Int)
  · rw [if_pos h, if_pos (by omega), Int.toNat_natCast]
    show Vergo.Outcome.done (decide (s.take t.length = t)) = _
    congr 1
    refine decide_eq_decide.mpr ⟨fun e => e ▸ List.take_prefix _ _, fun e => (List.prefix_iff_eq_take.mp e).symm⟩
  · rw [if_neg h]
    show Vergo.Outcome.done false = _
    rw [decide_eq_false fun e : t <+: s => by have := e.length_le; omega]
--]

theorem ends_with (s t : Text) (size : s.length < 72057594037927936) : ∃ b : Bool, b = decide (t <:+ s) ∧ NS.Callee1.Callee3.implementation s t = .done b := by
  refine ⟨_, rfl, ?_⟩
  unfold NS.Callee1.Callee3.implementation NS.Callee1.Callee3.Callee0.implementation
  by_cases h : (s.length : Int) ≥ (t.length : Int)
  · rw [if_pos h, wrap _ (by omega), if_pos (by omega), Int.toNat_natCast, List.take_length]
    show Vergo.Outcome.done (decide (s.drop _ = t)) = _
    congr 1
    refine decide_eq_decide.mpr ⟨fun e => e ▸ List.drop_suffix _ _, fun e => ?_⟩
    rw [show ((s.length : Int) - t.length).toNat = s.length - t.length by omega]; exact (List.suffix_iff_eq_drop.mp e).symm
  · rw [if_neg h]
    show Vergo.Outcome.done false = _
    rw [decide_eq_false fun e : t <:+ s => by have := e.length_le; omega]

theorem zone_at (s : Text) : -1 ≤ NS.Callee1.Callee6.Callee2.Callee1.Callee4.implementation s ∧ NS.Callee1.Callee6.Callee2.Callee1.Callee4.implementation s ≤ s.length := by
  unfold NS.Callee1.Callee6.Callee2.Callee1.Callee4.implementation
  rcases Vergo.indexText_spec s [37, 50, 53] with ⟨e, _⟩ | ⟨i, e, l, _⟩ <;> rw [e] <;> omega

--[ PLAIN: Callee1.Callee6.Callee2.Callee1.Callee3 Callee1.Callee6.Callee2.Callee5 Callee1.Callee6.Callee3.Callee0 Callee2.Callee0
theorem NS.PLAIN.plain {n N : Nat} (small : n < 72057594037927936) (enough : 4 * n + 1000 ≤ N) (mode : BitVec 8) {s : Text} (size : s.length ≤ n) :
    Done (fun r : Text × GoRecords.Error => NS.PLAIN.Step.done r.1 r.2) (fun r => r.1.length ≤ n) N (fun f => NS.PLAIN.implementation s mode f) :=
  ⟨(_, _), Nat.le_trans (RuleUnescape.unescaped_size s mode) size, fun f hf => NS.PLAIN.written s mode (by omega) f (by omega)⟩
--]
theorem lower {n N : Nat} (small : n < 72057594037927936) (enough : 4 * n + 1000 ≤ N) {s : Text} (size : s.length ≤ n) :
    Done NS.Callee1.Callee2.Step.done (fun _ => True) N (fun f => NS.Callee1.Callee2.implementation s f) :=
  ⟨_, trivial, fun f hf => NS.Callee1.Callee2.written s ⟨by omega, .inr (.inl (by omega))⟩ f (by omega)⟩

/-- What this needs to know about net/url's escape. -/
def Escapes {S : Type} (implementation : Text → BitVec 8 → Nat → S) (done : Text → S) : Prop :=
  ∀ (s : Text) (mode : BitVec 8), s.length < 72057594037927936 → ∃ t, ∀ f, 3 * s.length + 3 ≤ f → implementation s mode f = done t

/-- Follow a function to each of its results. `cs` says what the functions return that it calls, and `ds` those without a loop. -/
syntax "follow " "[" term,* "]" "[" term,* "]" : tactic
macro_rules
  | `(tactic| follow [$cs,*] [$ds,*]) => do
    let checks ← ds.getElems.mapM fun d => `(tactic| (refine check $d ?_; intro r known))
    let calls ← cs.getElems.mapM fun c => `(tactic| (refine call $c (fun _ => rfl) ?_; intro r known))
    `(tactic| repeat' first
      | (refine each ?_ ?_ <;> intro cond)
      $[| $calls:tactic]*
      $[| $checks:tactic]*)

/-- Add what a search finds, wherever the function `name` is mentioned. -/
elab "searched " name:ident known:ident : tactic => do
  let (name, known) := (← realizeGlobalConstNoOverloadWithInfo name, ← realizeGlobalConstNoOverloadWithInfo known)
  for e in ← allTerms do
    if e.isAppOfArity name 1 && !e.hasLooseBVars then learn do
      mkAppM known #[e.appArg!]

/-- A place where Go would panic, but that it does not get to. -/
syntax "avoided" : tactic
macro_rules | `(tactic| avoided) => `(tactic| (
  refine never ?_
  try simp only [Last] at *
  try simp (disch := omega) only [wrap, List.length_drop, List.length_take, List.length_cons, List.length_nil, Int.toNat_natCast, Int.toNat_zero, decide_eq_true_eq] at *
  omega))

theorem host_found (s : Text) : Found s 58 (NS.Callee1.Callee6.Callee2.Callee1.Callee5.implementation s) := by byte_found
theorem host_colon (s : Text) : -1 ≤ NS.Callee1.Callee6.Callee2.Callee1.Callee5.implementation s ∧ NS.Callee1.Callee6.Callee2.Callee1.Callee5.implementation s < s.length :=
  ⟨(host_found s).1, (host_found s).2.1⟩
theorem path_at (s : Text) : -1 ≤ NS.Callee1.Callee6.Callee1.implementation s ∧ NS.Callee1.Callee6.Callee1.implementation s < s.length := by
  have h : Found s 47 (NS.Callee1.Callee6.Callee1.implementation s) := by byte_found
  exact ⟨h.1, h.2.1⟩

theorem apart {s : Text} {a b : Int} (ha : Last s 91 a) (hb : Last s 93 b) (za : a = 0) (zb : 0 ≤ b) : b ≠ 0 := by
  intro e
  subst za; subst e
  exact absurd ((ha.2.2.1 (by omega)).symm.trans (hb.2.2.1 (by omega))) (by decide)

theorem both_ends {s : Text} {a : Int} (h : Last s 58 a) (first : NS.Callee1.Callee6.Callee2.Callee1.Callee5.implementation s ≠ -1) : 0 ≤ a :=
  Classical.byContradiction fun no => h.2.2.2 (by omega) _ (by have := host_colon s; omega) (host_colon s).2 ((host_found s).2.2 (by have := (host_colon s).1; exact (by omega : 0 ≤ NS.Callee1.Callee6.Callee2.Callee1.Callee5.implementation s)))

theorem host {n N : Nat} (small : n < 72057594037927936) (enough : 4 * n + 1000 ≤ N) (scheme x : Text) {s : Text} (size : s.length ≤ n) :
    Done (fun r : Text × GoRecords.Error => NS.Callee1.Callee6.Callee2.Callee1.Step.done r.1 r.2) (fun _ => True) N (fun f => NS.Callee1.Callee6.Callee2.Callee1.implementation scheme s x f) := by
  have opens : Done NS.Callee1.Callee6.Callee2.Callee1.Callee0.Step.done (Last s 91) N (fun f => NS.Callee1.Callee6.Callee2.Callee1.Callee0.implementation s f) :=
    call (NS.Callee1.Callee6.Callee2.Callee1.Callee0.Callee0.last s 91 (N := N) (by omega) (by omega)) (fun _ => rfl) fun r h => leaf r h rfl
  have closes : Done NS.Callee1.Callee6.Callee2.Callee1.Callee1.Step.done (Last s 93) N (fun f => NS.Callee1.Callee6.Callee2.Callee1.Callee1.implementation s f) :=
    call (NS.Callee1.Callee6.Callee2.Callee1.Callee1.Callee0.last s 93 (N := N) (by omega) (by omega)) (fun _ => rfl) fun r h => leaf r h rfl
  have colon : Done NS.Callee1.Callee6.Callee2.Callee1.Callee6.Step.done (Last s 58) N (fun f => NS.Callee1.Callee6.Callee2.Callee1.Callee6.implementation s f) :=
    call (NS.Callee1.Callee6.Callee2.Callee1.Callee6.Callee0.last s 58 (N := N) (by omega) (by omega)) (fun _ => rfl) fun r h => leaf r h rfl
  unfold NS.Callee1.Callee6.Callee2.Callee1.implementation
  follow [opens, closes, colon, port _ (N := N) (by bounds) (by bounds), NS.Callee1.Callee6.Callee2.Callee1.Callee3.plain small enough _ (by bounds)] []
  all_goals try exact leaf₂ trivial
  all_goals
    searched NS.Callee1.Callee6.Callee2.Callee1.Callee4.implementation zone_at
    searched NS.Callee1.Callee6.Callee2.Callee1.Callee5.implementation host_colon
    first
    | avoided
    | (have := both_ends (by assumption) (by assumption); avoided)
    | (have := apart (by assumption) (by assumption) (by assumption) (by omega); avoided)

/-- The results are nil and an error, or a URL and no error. -/
def Known (r : GoRecords.URLPointer × GoRecords.Error) : Prop := r.1.f_NonNil = decide (r.2.f_Kind = 0)

theorem decoded {n N : Nat} (small : n < 72057594037927936) (enough : 4 * n + 1000 ≤ N) (escape : Escapes NS.Callee1.Callee6.Callee3.Callee1.implementation NS.Callee1.Callee6.Callee3.Callee1.Step.done)
    (mode : BitVec 8) {s : Text} (size : s.length ≤ n) :
    Done (fun r : Text × Text × GoRecords.Error => NS.Callee1.Callee6.Callee3.Step.done r.1 r.2.1 r.2.2) (fun _ => True) N (fun f => NS.Callee1.Callee6.Callee3.implementation s mode f) := by
  have again {t : Text} (h : t.length ≤ n) : Done NS.Callee1.Callee6.Callee3.Callee1.Step.done (fun _ => True) N (fun f => NS.Callee1.Callee6.Callee3.Callee1.implementation t mode f) := by
    obtain ⟨r, go⟩ := escape t mode (by omega)
    exact ⟨r, trivial, fun f hf => go f (by omega)⟩
  unfold NS.Callee1.Callee6.Callee3.implementation
  follow [NS.Callee1.Callee6.Callee3.Callee0.plain small enough _ size, again (by bounds)] []
  all_goals exact leaf₃ trivial

theorem authority {n N : Nat} (small : n < 72057594037927936) (enough : 4 * n + 1000 ≤ N) (scheme x : Text) {s : Text} (size : s.length ≤ n) :
    Done (fun r : GoRecords.UserinfoPointer × Text × GoRecords.Error => NS.Callee1.Callee6.Callee2.Step.done r.1 r.2.1 r.2.2) (fun _ => True) N
      (fun f => NS.Callee1.Callee6.Callee2.implementation scheme s x f) := by
  have at_ : Done NS.Callee1.Callee6.Callee2.Callee0.Step.done (Last s 64) N (fun f => NS.Callee1.Callee6.Callee2.Callee0.implementation s f) :=
    call (NS.Callee1.Callee6.Callee2.Callee0.Callee0.last s 64 (N := N) (by omega) (by omega)) (fun _ => rfl) fun r h => leaf r h rfl
  unfold NS.Callee1.Callee6.Callee2.implementation
  follow [at_, host small enough _ _ (by bounds), user _ (N := N) (by bounds) (by bounds), NS.Callee1.Callee6.Callee2.Callee5.plain small enough _ (by bounds)]
    [NS.Callee1.Callee6.Callee2.Callee4.parts _ (by bounds)]
  all_goals first | exact leaf₃ trivial | avoided

theorem prefix_size {s t : Text} {b : Bool} (h : b = decide (t <+: s)) (yes : b = true) : (t.length : Int) ≤ s.length := by
  have := (of_decide_eq_true (h.symm.trans yes)).length_le; omega
theorem suffix_size {s t : Text} {b : Bool} (h : b = decide (t <:+ s)) (yes : b = true) : (t.length : Int) ≤ s.length := by
  have := (of_decide_eq_true (h.symm.trans yes)).length_le; omega
/-- One of the results that `Known` allows. -/
macro "outcome" : tactic => `(tactic| (refine leaf₂ ?_; first | assumption | rfl | (simp_all [Known]; done)))

theorem rest {n N : Nat} (small : n < 72057594037927936) (enough : 4 * n + 1000 ≤ N) (escape : Escapes NS.Callee1.Callee6.Callee3.Callee1.implementation NS.Callee1.Callee6.Callee3.Callee1.Step.done)
    (given : GoRecords.URL) (request : Bool) (x : Text) {s : Text} (size : s.length ≤ n) :
    Done (fun r : GoRecords.URLPointer × GoRecords.Error => NS.Callee1.Callee6.Step.done r.1 r.2) Known N (fun f => NS.Callee1.Callee6.implementation given s request x f) := by
  unfold NS.Callee1.Callee6.implementation
  follow [authority small enough _ _ (by bounds), decoded small enough escape _ (by bounds)] [NS.Callee1.Callee6.Callee0.tells _ _]
  all_goals first
    | outcome
    | (searched NS.Callee1.Callee6.Callee1.implementation path_at
       first
       | avoided
       | (have := prefix_size (by assumption) (by assumption); avoided))

theorem parsed {n N : Nat} (small : n < 72057594037927936) (enough : 4 * n + 1000 ≤ N) (escape : Escapes NS.Callee1.Callee6.Callee3.Callee1.implementation NS.Callee1.Callee6.Callee3.Callee1.Step.done)
    (request : Bool) (x : Text) {s : Text} (size : s.length ≤ n) :
    Done (fun r : GoRecords.URLPointer × GoRecords.Error => NS.Callee1.Step.done r.1 r.2) Known N (fun f => NS.Callee1.implementation s request x f) := by
  unfold NS.Callee1.implementation
  follow [control _ (N := N) (by bounds) (by bounds), scheme _ (N := N) (by bounds) (by bounds), lower small enough (by bounds), rest small enough escape _ _ _ (by bounds)]
    [ends_with _ _ (by bounds), NS.Callee1.Callee5.tells _ _, NS.Callee1.Callee7.parts _ (by bounds), NS.Callee1.Callee9.parts _ (by bounds)]
  all_goals first
    | outcome
    | (have := suffix_size (by assumption) (by assumption); avoided)

theorem fragment {n N : Nat} (small : n < 72057594037927936) (enough : 4 * n + 1000 ≤ N) (escape : Escapes NS.Callee2.Callee1.implementation NS.Callee2.Callee1.Step.done)
    (mode : BitVec 8) {s : Text} (size : s.length ≤ n) :
    Done (fun r : Text × Text × GoRecords.Error => NS.Callee2.Step.done r.1 r.2.1 r.2.2) (fun _ => True) N (fun f => NS.Callee2.implementation s mode f) := by
  have again {t : Text} (h : t.length ≤ n) : Done NS.Callee2.Callee1.Step.done (fun _ => True) N (fun f => NS.Callee2.Callee1.implementation t mode f) := by
    obtain ⟨r, go⟩ := escape t mode (by omega)
    exact ⟨r, trivial, fun f hf => go f (by omega)⟩
  unfold NS.Callee2.implementation
  follow [NS.Callee2.Callee0.plain small enough _ size, again (by bounds)] []
  all_goals exact leaf₃ trivial

/-- url.Parse always ends without a panic. It returns nil and an error, or a URL and no error. -/
theorem parses (escape₁ : Escapes NS.Callee1.Callee6.Callee3.Callee1.implementation NS.Callee1.Callee6.Callee3.Callee1.Step.done)
    (escape₂ : Escapes NS.Callee2.Callee1.implementation NS.Callee2.Callee1.Step.done) (x : Text) {s : Text} (size : s.length < 72057594037927936) :
    ∃ url e, url.f_NonNil = decide (e.f_Kind = 0) ∧ ∀ f, 4 * s.length + 1000 ≤ f → NS.implementation s x f = .done url e := by
  have small := size
  have enough : 4 * s.length + 1000 ≤ 4 * s.length + 1000 := Nat.le_refl _
  suffices h : Done (fun r : GoRecords.URLPointer × GoRecords.Error => NS.Step.done r.1 r.2) Known (4 * s.length + 1000) (fun f => NS.implementation s x f) by
    obtain ⟨r, q, go⟩ := h
    exact ⟨r.1, r.2, q, go⟩
  unfold NS.implementation
  follow [parsed small enough escape₁ _ _ (by bounds), fragment small enough escape₂ _ (by bounds)] [NS.Callee0.parts _ (by bounds)]
  all_goals first
    | outcome
    | (refine never ?_; simp_all [Known]; done)

theorem escapes₁ : Escapes NS.Callee1.Callee6.Callee3.Callee1.implementation NS.Callee1.Callee6.Callee3.Callee1.Step.done :=
  fun s mode size => ⟨_, fun f hf => NS.Callee1.Callee6.Callee3.Callee1.written s mode (by omega) f (by omega)⟩
theorem escapes₂ : Escapes NS.Callee2.Callee1.implementation NS.Callee2.Callee1.Step.done :=
  fun s mode size => ⟨_, fun f hf => NS.Callee2.Callee1.written s mode (by omega) f (by omega)⟩

theorem ends (s x : Text) : ∃ r : GoRecords.URLPointer × GoRecords.Error, Known r ∧
    (s.length < 72057594037927936 → ∀ f, 4 * s.length + 1000 ≤ f → NS.implementation s x f = .done r.1 r.2) := by
  by_cases size : s.length < 72057594037927936
  · obtain ⟨url, e, known, go⟩ := parses escapes₁ escapes₂ x size
    exact ⟨(url, e), known, fun _ => go⟩
  · obtain ⟨url, e, known, _⟩ := parses escapes₁ escapes₂ x (s := []) (by decide)
    exact ⟨(url, e), known, fun h => absurd h size⟩

/-- What url.Parse returns for a text, if x has the answers of the calls that Vergo does not know. -/
@[irreducible] noncomputable def _root_.NS.address (s x : Text) : GoRecords.URLPointer := (ends s x).choose.1
@[irreducible] noncomputable def _root_.NS.failure (s x : Text) : GoRecords.Error := (ends s x).choose.2
theorem _root_.NS.written (s x : Text) (size : s.length < 72057594037927936) (f : Nat) (enough : 4 * s.length + 1000 ≤ f) :
    NS.implementation s x f = .done (NS.address s x) (NS.failure s x) := by
  unfold NS.address NS.failure
  exact (ends s x).choose_spec.2 size f enough
/-- The library adds this wherever a rule runs url.Parse. -/
theorem _root_.NS.known (s x : Text) : (NS.address s x).f_NonNil = decide ((NS.failure s x).f_Kind = 0) := by
  unfold NS.address NS.failure
  exact (ends s x).choose_spec.1
