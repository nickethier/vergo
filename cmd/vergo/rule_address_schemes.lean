/- What url.Parse returns for a text that starts with a known scheme, for the copy NS
   of it in a model: it finds this scheme, and the rest does not depend on which scheme
   it is, except that http and https allow fewer colons in a host. So two texts that
   differ only in such a scheme are refused together, and have the same host and path.
   prove_address.go puts this after rule_address_links.lean if the model joins such a
   scheme with another text. -/

/-- A scheme that url.Parse keeps as it is. -/
def Plain (w : Text) : Prop := w ≠ [] ∧ w.length < 1000 ∧ ∀ c ∈ w, 97 ≤ c.toNat ∧ c.toNat ≤ 122

instance (w : Text) : Decidable (Plain w) := by unfold Plain; infer_instance

theorem index_after {p h : Text} {c : BitVec 8} (no : c ∉ p) :
    Vergo.indexByte (p ++ h) c = if Vergo.indexByte h c = -1 then -1 else Vergo.indexByte h c + p.length := by
  unfold Vergo.indexByte
  rw [List.findIdx?_append, List.findIdx?_eq_none_iff.mpr (by intro x hx; simp; intro e; exact no (e ▸ hx))]
  cases List.findIdx? (· == c) h with
  | none => simp
  | some i => simp

theorem cut_known (s : Text) (size : s.length < 72057594037927936) :
    NS.Callee0.implementation s = .done (if Vergo.indexByte s 35 = -1 then (s, [], false) else (s.take (Vergo.indexByte s 35).toNat, s.drop (Vergo.indexByte s 35 + 1).toNat, true)) := by
  have at_ := index_known s 35
  -- Go 1.26 searches directly. Go 1.27 checks for a one-byte match first.
  have e : NS.Callee0.Callee0.Callee0.implementation s = Vergo.indexByte s 35 := by
    first | rfl | exact Vergo.indexByte_self s 35
  unfold NS.Callee0.implementation NS.Callee0.Callee0.implementation
  simp only [e]
  generalize Vergo.indexByte s 35 = i at *
  obtain ⟨low, high, _⟩ := at_
  by_cases h : i = -1
  · subst h; rfl
  · rw [if_pos (by omega), wrap _ (by omega), if_pos (by omega), if_pos (by omega), if_neg h, Int.add_comm]
    simp [Vergo.Outcome.bind]

theorem cut_after {p h : Text} (no : 35 ∉ p) (size : (p ++ h).length < 72057594037927936) :
    ∃ a b t, a.length ≤ h.length ∧ NS.Callee0.implementation h = .done (a, b, t) ∧ NS.Callee0.implementation (p ++ h) = .done (p ++ a, b, t) := by
  rw [cut_known _ size, cut_known h (by rw [List.length_append] at size; omega), index_after no]
  have low := (index_known h 35).1
  by_cases e : Vergo.indexByte h 35 = -1
  · exact ⟨h, [], false, Nat.le_refl _, by rw [if_pos e], by rw [if_pos e, if_pos rfl]⟩
  · refine ⟨_, _, _, ?_, by rw [if_neg e], ?_⟩
    · rw [List.length_take]; omega
    rw [if_neg e, if_neg (by omega)]
    have a : (Vergo.indexByte h 35 + (p.length : Int)).toNat = p.length + (Vergo.indexByte h 35).toNat := by omega
    have b : (Vergo.indexByte h 35 + (p.length : Int) + 1).toNat = p.length + (Vergo.indexByte h 35 + 1).toNat := by omega
    rw [a, b, List.take_length_add_append, List.drop_length_add_append]

def control_byte (c : BitVec 8) : Bool := c < 32 || c = 127

theorem control_from (s : Text) (size : s.length < 72057594037927936) (left i f : Nat) (h : left + i = s.length) (enough : left < f) :
    NS.Callee1.Callee0.run s f i = .done ((s.drop i).any control_byte) := by
  induction left generalizing i f with
  | zero =>
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [NS.Callee1.Callee0.run, NS.Callee1.Callee0.step, if_neg (by omega), List.drop_eq_nil_of_le (by omega)]; rfl
  | succ left ih =>
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have inside : i < s.length := by omega
    have next : (BitVec.ofInt 64 (1 + (i : Int))).toInt = ((i + 1 : Nat) : Int) := by rw [wrap _ (by omega)]; omega
    rw [NS.Callee1.Callee0.run, NS.Callee1.Callee0.step, if_pos (by omega), if_pos (by omega), next, Int.toNat_natCast, List.drop_eq_getElem_cons inside,
      List.getElem?_eq_getElem inside, Option.getD_some, List.any_cons, control_byte]
    by_cases a : s[i] < 32
    · rw [if_pos a, decide_eq_true a]; rfl
    by_cases b : s[i] = 127
    · rw [if_neg a, if_pos b, decide_eq_true b, Bool.or_true]; rfl
    rw [if_neg a, if_neg b]
    simp only [a, b, decide_false, Bool.or_self, Bool.false_or]
    exact ih (i + 1) f (by omega) (by omega)

theorem control_known (s : Text) (size : s.length < 72057594037927936) (f : Nat) (enough : s.length < f) :
    NS.Callee1.Callee0.implementation s f = .done (s.any control_byte) :=
  control_from s size s.length 0 f (by omega) enough

theorem scheme_from {w : Text} (plain : Plain w) (a : Text) (size : (w ++ 58 :: a).length < 72057594037927936) (left i f : Nat) (h : left + i = w.length) (enough : left < f) :
    NS.Callee1.Callee1.run (w ++ 58 :: a) f i = .done w a (GoRecords.Error.mk 0) := by
  have len : (w ++ 58 :: a).length = w.length + (a.length + 1) := by rw [List.length_append, List.length_cons]
  induction left generalizing i f with
  | zero =>
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have some := List.length_pos_iff.mpr plain.1
    have at_ : ((w ++ 58 :: a)[i]?).getD 0 = 58 := by
      obtain rfl : i = w.length := by omega
      simp
    have whole : List.drop (Int.toNat 0) (List.take (i : Int).toNat (w ++ 58 :: a)) = w := by
      obtain rfl : i = w.length := by omega
      simp
    have rest : List.drop (Int.toNat ((i : Int) + 1)) (List.take (Int.toNat ((w ++ 58 :: a).length : Int)) (w ++ 58 :: a)) = a := by
      obtain rfl : i = w.length := by omega
      rw [Int.toNat_natCast, List.take_length, show ((w.length : Int) + 1).toNat = w.length + 1 by omega, List.drop_length_add_append]; rfl
    rw [NS.Callee1.Callee1.run, NS.Callee1.Callee1.step, if_pos (by omega), if_pos (by omega), wrap _ (by omega), Int.toNat_natCast, at_, Int.add_comm 1]
    rw [Int.toNat_natCast] at whole
    simp only [whole, rest, eq_true (show 0 ≤ 0 ∧ 0 ≤ (i : Int) ∧ (i : Int) ≤ ((w ++ 58 :: a).length : Int) by omega), eq_false (show ¬ (i : Int) = 0 by omega),
      eq_true (show 0 ≤ (i : Int) + 1 ∧ (i : Int) + 1 ≤ ((w ++ 58 :: a).length : Int) ∧ ((w ++ 58 :: a).length : Int) ≤ ((w ++ 58 :: a).length : Int) by omega)]
    rfl
  | succ left ih =>
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have inside : i < w.length := by omega
    have at_ : ((w ++ 58 :: a)[i]?).getD 0 = w[i] := by rw [List.getElem?_append_left inside, List.getElem?_eq_getElem inside]; rfl
    have letter := plain.2.2 _ (List.getElem_mem inside)
    rw [NS.Callee1.Callee1.run, NS.Callee1.Callee1.step, if_pos (by omega), if_pos (by omega), wrap _ (by omega), Int.toNat_natCast, at_,
      if_pos (show (97 : BitVec 8) ≤ _ from letter.1), if_pos (show _ ≤ (122 : BitVec 8) from letter.2), show 1 + (i : Int) = ((i + 1 : Nat) : Int) by omega]
    exact ih (i + 1) f (by omega) (by omega)

theorem scheme_known {w : Text} (plain : Plain w) (a : Text) (size : (w ++ 58 :: a).length < 72057594037927936) (f : Nat) (enough : w.length < f) :
    NS.Callee1.Callee1.implementation (w ++ 58 :: a) f = .done w a (GoRecords.Error.mk 0) :=
  scheme_from plain a size w.length 0 f (by omega) enough

theorem lower_known {w : Text} (plain : Plain w) (f : Nat) (enough : 4000 ≤ f) : NS.Callee1.Callee2.implementation w f = .done w := by
  rw [NS.Callee1.Callee2.written w ⟨by have := plain.2.1; omega, .inr (.inl (by have := plain.2.1; omega))⟩ f (by have := plain.2.1; omega), RuleCase.lower_same]
  intro i hi
  rw [List.getElem?_eq_getElem hi]
  have := plain.2.2 _ (List.getElem_mem hi)
  simp only [Option.getD_some]; omega

/-- url.Parse treats the hosts of both schemes in the same way. -/
def Alike (v w : Text) : Prop := (v = [104, 116, 116, 112] ∨ v = [104, 116, 116, 112, 115]) ↔ (w = [104, 116, 116, 112] ∨ w = [104, 116, 116, 112, 115])

instance (v w : Text) : Decidable (Alike v w) := by unfold Alike; infer_instance

theorem either {S : Type} {a b : Prop} [Decidable a] [Decidable b] (x y : S) : (if a then x else if b then x else y) = if a ∨ b then x else y := by
  by_cases a <;> by_cases b <;> simp [*]

theorem host_alike {v w : Text} (same : Alike v w) (s : Text) (f : Nat) :
    NS.Callee1.Callee6.Callee2.Callee1.implementation v s f = NS.Callee1.Callee6.Callee2.Callee1.implementation w s f := by
  unfold NS.Callee1.Callee6.Callee2.Callee1.implementation
  simp only [either, show (v = [104, 116, 116, 112] ∨ v = [104, 116, 116, 112, 115]) = (w = [104, 116, 116, 112] ∨ w = [104, 116, 116, 112, 115]) from propext same]

theorem authority_alike {v w : Text} (same : Alike v w) (s : Text) (f : Nat) :
    NS.Callee1.Callee6.Callee2.implementation v s f = NS.Callee1.Callee6.Callee2.implementation w s f := by
  unfold NS.Callee1.Callee6.Callee2.implementation
  simp only [host_alike same]

/-- The same URL with the scheme w. -/
def put (w : Text) (p : GoRecords.URLPointer) : GoRecords.URLPointer := if p.f_NonNil then GoRecords.URLPointer.mk true { p.f_Value with f_Scheme := w } else p

theorem run_through {A B C : Type} (g : B → C) (x : Vergo.Run A) (k : A → B) (p e : B) : g (Vergo.Run.bind x k p e) = Vergo.Run.bind x (fun r => g (k r)) (g p) (g e) := by cases x <;> rfl
theorem run_done {A B : Type} (a : A) (k : A → B) (p e : B) : Vergo.Run.bind (.done a) k p e = k a := rfl
theorem outcome_through {A B C : Type} (g : B → C) (x : Vergo.Outcome A) (k : A → B) (p : B) : g (Vergo.Outcome.bindOr x k p) = Vergo.Outcome.bindOr x (fun r => g (k r)) (g p) := by cases x <;> rfl

def put₆ (w : Text) : NS.Callee1.Callee6.Step → NS.Callee1.Callee6.Step
  | .done p e => .done (put w p) e
  | other => other
def put₁ (w : Text) : NS.Callee1.Step → NS.Callee1.Step
  | .done p e => .done (put w p) e
  | other => other
def put₀ (w : Text) : NS.Step → NS.Step
  | .done p e => .done (put w p) e
  | other => other

theorem rest_alike {v w : Text} (hv : v ≠ []) (hw : w ≠ []) (same : Alike v w) (o h p rf q rp rr : Text) (u : GoRecords.UserinfoPointer) (fq oh : Bool) (r : Text) (b : Bool) (f : Nat) :
    NS.Callee1.Callee6.implementation (GoRecords.URL.mk w o u h p rf q rp rr fq oh) r b f =
      put₆ w (NS.Callee1.Callee6.implementation (GoRecords.URL.mk v o u h p rf q rp rr fq oh) r b f) := by
  unfold NS.Callee1.Callee6.implementation
  simp only [if_pos hv, if_pos hw, authority_alike same, apply_ite (put₆ w), run_through (put₆ w), outcome_through (put₆ w)]
  rfl

theorem rest_then {v w : Text} (hv : v ≠ []) (hw : w ≠ []) (same : Alike v w) (o h p rf q rp rr : Text) (u : GoRecords.UserinfoPointer) (fq oh : Bool) (r : Text) (b : Bool) (f : Nat) :
    Vergo.Run.bind (NS.Callee1.ran6 (NS.Callee1.Callee6.implementation (GoRecords.URL.mk w o u h p rf q rp rr fq oh) r b f)) (fun r => NS.Callee1.Step.done r.1 r.2) .panic .exhausted =
      put₁ w (Vergo.Run.bind (NS.Callee1.ran6 (NS.Callee1.Callee6.implementation (GoRecords.URL.mk v o u h p rf q rp rr fq oh) r b f)) (fun r => NS.Callee1.Step.done r.1 r.2) .panic .exhausted) := by
  rw [rest_alike hv hw same]
  cases NS.Callee1.Callee6.implementation (GoRecords.URL.mk v o u h p rf q rp rr fq oh) r b f <;> rfl

theorem free {w : Text} (plain : Plain w) (t : Text) : (w ++ 58 :: t).any control_byte = t.any control_byte := by
  rw [List.any_append, List.any_cons, List.any_eq_false.mpr (fun c h => ?_)]
  · rfl
  · have := plain.2.2 c h
    have a : ¬ c < 32 := fun h => by have : c.toNat < 32 := h; omega
    have b : ¬ c = 127 := fun h => by have : c.toNat = 127 := congrArg BitVec.toNat h; omega
    rw [control_byte, decide_eq_false a, decide_eq_false b]; decide

theorem parse_alike {v w : Text} (pv : Plain v) (pw : Plain w) (same : Alike v w) (shorter : v.length ≤ w.length) (t : Text) (b : Bool) (f : Nat) (enough : t.length + 4000 ≤ f) (size : (w ++ 58 :: t).length < 72057594037927936) :
    NS.Callee1.implementation (w ++ 58 :: t) b f = put₁ w (NS.Callee1.implementation (v ++ 58 :: t) b f) := by
  have hv := pv.2.1
  have hw := pw.2.1
  have sw := size
  rw [List.length_append, List.length_cons] at size
  have sv : (v ++ 58 :: t).length < 72057594037927936 := by rw [List.length_append, List.length_cons]; omega
  have star : ∀ x : Text, x ++ 58 :: t ≠ [42] := fun x e => absurd (e ▸ (by simp : (58 : BitVec 8) ∈ x ++ 58 :: t)) (by decide)
  have some : ∀ x : Text, x ++ 58 :: t ≠ [] := by simp
  unfold NS.Callee1.implementation
  rw [control_known _ sv f (by rw [List.length_append, List.length_cons]; omega), control_known _ sw f (by rw [List.length_append, List.length_cons]; omega), free pv, free pw]
  cases t.any control_byte
  · rw [scheme_known pv t sv f (by omega), scheme_known pw t sw f (by omega)]
    simp only [NS.Callee1.ran0, NS.Callee1.ran1, run_done, if_neg (some _), if_neg (star _), Bool.false_eq_true, if_false, decide_true, Bool.not_true]
    rw [lower_known pv f (by omega), lower_known pw f (by omega)]
    simp only [NS.Callee1.ran2, run_done, if_pos pv.1, if_pos pw.1, rest_then pv.1 pw.1 same, apply_ite (put₁ w), outcome_through (put₁ w)]
    rfl
  · rfl

/-- url.Parse of two texts that differ only in the scheme. -/
theorem alike {v w : Text} (pv : Plain v) (pw : Plain w) (same : Alike v w) (shorter : v.length ≤ w.length) (h : Text) (f : Nat) (enough : 4 * h.length + 9000 ≤ f) (size : (w ++ 58 :: h).length < 72057594037927936) :
    NS.implementation (w ++ 58 :: h) f = put₀ w (NS.implementation (v ++ 58 :: h) f) := by
  have none : ∀ {x : Text}, Plain x → 35 ∉ x ++ [58] := fun p i => by
    rcases List.mem_append.mp i with i | i
    · exact absurd (p.2.2 _ i) (by decide)
    · exact absurd i (by decide)
  have hv := pv.2.1
  have hw := pw.2.1
  rw [List.length_append, List.length_cons] at size
  obtain ⟨a, b, c, short, e, ev⟩ := cut_after (h := h) (none pv) (by simp; omega)
  obtain ⟨a', b', c', _, e', ew⟩ := cut_after (h := h) (none pw) (by simp; omega)
  obtain ⟨rfl, rfl, rfl⟩ : a = a' ∧ b = b' ∧ c = c' := by rw [e] at e'; injection e' with e'; injection e' with x y; injection y with y z; exact ⟨x, y, z⟩
  rw [List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append] at ev ew
  unfold NS.implementation
  rw [ev, ew]
  simp only [Vergo.Outcome.bindOr]
  rw [parse_alike pv pw same shorter a false f (by omega) (by rw [List.length_append, List.length_cons]; omega)]
  cases NS.Callee1.implementation (v ++ 58 :: a) false f with
  | done p err =>
    cases p with
    | mk nonnil u => cases nonnil <;> simp only [put₁, put, NS.ran1, run_done, if_true, apply_ite (put₀ w), run_through (put₀ w), Bool.false_eq_true, if_false] <;> rfl
  | _ => rfl

theorem address_alike {v w : Text} (pv : Plain v) (pw : Plain w) (same : Alike v w) (shorter : v.length ≤ w.length) (h : Text) (size : (w ++ 58 :: h).length < 72057594037927936) :
    NS.address (w ++ 58 :: h) = put w (NS.address (v ++ 58 :: h)) ∧ NS.failure (w ++ 58 :: h) = NS.failure (v ++ 58 :: h) := by
  have hv := pv.2.1
  have hw := pw.2.1
  have go := alike pv pw same shorter h (4 * h.length + 9000) (Nat.le_refl _) size
  rw [List.length_append, List.length_cons] at size
  rw [NS.written _ (by simp; omega) _ (by simp; omega), NS.written _ (by simp; omega) _ (by simp; omega)] at go
  injection go with a b
  exact ⟨a, b⟩

/-- Whether url.Parse refuses a text after a scheme v, and what it returns. -/
@[irreducible] noncomputable def _root_.NS.refuses (v h : Text) : BitVec 8 := (NS.failure (v ++ 58 :: h)).f_Kind
@[irreducible] noncomputable def _root_.NS.reaches (v h : Text) : GoRecords.URL := (NS.address (v ++ 58 :: h)).f_Value

/-- What url.Parse returns for a text that starts with the scheme w, in terms of what it returns with another one. -/
theorem _root_.NS.starts (v w : Text) (pv : Plain v) (pw : Plain w) (same : Alike v w) (shorter : v.length ≤ w.length) (h : Text)
    (f : Nat) (size : (w ++ 58 :: h).length < 72057594037927936) (enough : 4 * (w ++ 58 :: h).length + 9000 ≤ f) :
    NS.implementation (w ++ 58 :: h) f = if NS.refuses v h = 0
      then .done (GoRecords.URLPointer.mk true (GoRecords.URL.mk w (NS.reaches v h).f_Opaque (NS.reaches v h).f_User (NS.reaches v h).f_Host (NS.reaches v h).f_Path (NS.reaches v h).f_Fragment
        (NS.reaches v h).f_RawQuery (NS.reaches v h).f_RawPath (NS.reaches v h).f_RawFragment (NS.reaches v h).f_ForceQuery (NS.reaches v h).f_OmitHost)) (GoRecords.Error.mk 0)
      else .done (GoRecords.URLPointer.mk false (NS.reaches v h)) (GoRecords.Error.mk (NS.refuses v h)) := by
  unfold NS.refuses NS.reaches
  rw [NS.written _ size _ (by omega)]
  obtain ⟨a, b⟩ := address_alike pv pw same shorter h size
  have k := NS.known (v ++ 58 :: h)
  rw [a, b]
  generalize NS.address (v ++ 58 :: h) = p at *
  generalize NS.failure (v ++ 58 :: h) = e at *
  obtain ⟨n, u⟩ := p
  obtain ⟨e⟩ := e
  by_cases z : e = 0
  · subst z; obtain rfl : n = true := by simpa using k
    rfl
  · obtain rfl : n = false := k.trans (decide_eq_false z)
    rw [if_neg z]; rfl
