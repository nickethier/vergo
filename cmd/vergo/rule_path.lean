import RuleText

/- What path.Clean returns.

   Go reads the path once, and keeps the elements written so far in a buffer. `clean`
   says the same with a list of elements, the last one first. This is proved here
   once, for every model whose loop makes the moves below. -/
namespace RulePath
open Lean Meta Elab Tactic RuleArithmetic RuleText

/-- What a result starts with before it has an element. -/
def root (rooted : Bool) : Text := if rooted then [47#8] else []

/-- The result for the elements in `es`, the last one first. -/
def render (rooted : Bool) : List Text → Text
  | [] => root rooted
  | e :: es => render rooted es ++ (if render rooted es = root rooted then [] else [47#8]) ++ e

/-- The elements after the next one, `e`. -/
def put (rooted : Bool) (es : List Text) (e : Text) : List Text :=
  if e = [46#8] then es
  else if e = [46#8, 46#8] then
    match es with
    | [] => if rooted then [] else [[46#8, 46#8]]
    | x :: xs => if x = [46#8, 46#8] then (if rooted then x :: xs else [46#8, 46#8] :: x :: xs) else xs
  else e :: es

def element (s : Text) : Text := s.takeWhile (· != 47#8)
def rest (s : Text) : Text := s.dropWhile (· != 47#8)

/-- The elements of the result for `es` followed by the path `s`. -/
def walk (rooted : Bool) : Nat → List Text → Text → List Text
  | 0, es, _ => es
  | _ + 1, es, [] => es
  | n + 1, es, c :: s => if c = 47#8 then walk rooted n es s else walk rooted n (put rooted es (element (c :: s))) (rest (c :: s))

def orDot (s : Text) : Text := if s = [] then [46#8] else s

/-- What `path.Clean(s)` returns. -/
def clean (s : Text) : Text := orDot (render (s[0]? == some 47#8) (walk (s[0]? == some 47#8) s.length [] s))

/-- path.Clean needs an int for the length of its input. Every Go string has one. -/
def Fits (s : Text) : Prop := (s.length : Int) ≤ 9223372036854775807

/-! ### The elements of a result -/

/-- An element of a result: not empty, no slash, and not a dot. -/
def Plain (e : Text) : Prop := e ≠ [] ∧ 47#8 ∉ e ∧ e ≠ [46#8]

/-- Plain elements. Those that are two dots come first, and only without a root. -/
def Good (rooted : Bool) : List Text → Prop
  | [] => True
  | e :: es => Plain e ∧ (e = [46#8, 46#8] → rooted = false ∧ ∀ x ∈ es, x = [46#8, 46#8]) ∧ Good rooted es

theorem good_put {rooted : Bool} {es : List Text} {e : Text} (h : Good rooted es) (some : e ≠ []) (slash : 47#8 ∉ e) : Good rooted (put rooted es e) := by
  unfold put
  split
  · exact h
  · split
    · match es, h with
      | [], _ => cases rooted <;> simp [Good, Plain]
      | x :: xs, h =>
        simp only
        split
        · next e2 =>
          have := h.2.1 e2
          rw [this.1, if_neg (by decide)]
          refine ⟨by simp [Plain], fun _ => ⟨rfl, ?_⟩, by rw [← this.1]; exact h⟩
          intro y hy
          rcases List.mem_cons.mp hy with e | e
          · rw [e, e2]
          · exact this.2 _ e
        · exact h.2.2
    · next a b => exact ⟨⟨some, slash, a⟩, fun e => absurd e b, h⟩

theorem element_rest (s : Text) : element s ++ rest s = s := List.takeWhile_append_dropWhile
theorem element_slash (s : Text) : 47#8 ∉ element s := by
  induction s with
  | nil => simp [element]
  | cons c s ih =>
    by_cases h : c = 47#8
    · simp [element, h]
    · simp only [element, List.takeWhile_cons, bne_iff_ne, ne_eq, h, not_false_eq_true, if_true, List.mem_cons, not_or]
      exact ⟨fun e => h e.symm, ih⟩
theorem element_some {c : BitVec 8} (s : Text) (h : c ≠ 47#8) : element (c :: s) = c :: element s := List.takeWhile_cons_of_pos (by simpa using h)
theorem rest_some {c : BitVec 8} (s : Text) (h : c ≠ 47#8) : rest (c :: s) = rest s := List.dropWhile_cons_of_pos (by simpa using h)
theorem rest_starts (s : Text) : (rest s)[0]? = none ∨ (rest s)[0]? = some 47#8 := by
  induction s with
  | nil => simp [rest]
  | cons c s ih =>
    by_cases h : c = 47#8
    · simp [rest, h]
    · rwa [rest_some _ h]
theorem rest_length (s : Text) : (element s).length + (rest s).length = s.length := by
  rw [← List.length_append, element_rest]

theorem good_walk {rooted : Bool} (n : Nat) {es : List Text} (s : Text) (h : Good rooted es) : Good rooted (walk rooted n es s) := by
  induction n generalizing es s with
  | zero => exact h
  | succ n ih =>
    cases s with
    | nil => exact h
    | cons c s =>
      rw [walk]; split
      · exact ih _ h
      · next e => exact ih _ (good_put h (by rw [element_some _ e]; simp) (element_slash _))

/-! ### The loop -/

/-- The length of the result that a parent element cannot take away. -/
def low (rooted : Bool) : List Text → Nat
  | [] => (root rooted).length
  | e :: es => if e = [46#8, 46#8] then (render rooted (e :: es)).length else low rooted es

theorem render_root (rooted : Bool) (es : List Text) : ∃ t, render rooted es = root rooted ++ t := by
  induction es with
  | nil => exact ⟨[], by simp [render]⟩
  | cons e es ih => obtain ⟨t, h⟩ := ih; exact ⟨_, by rw [render, h, List.append_assoc, List.append_assoc]⟩
theorem render_least (rooted : Bool) (es : List Text) : (root rooted).length ≤ (render rooted es).length := by
  obtain ⟨t, h⟩ := render_root rooted es; rw [h, List.length_append]; omega
theorem render_is_root (rooted : Bool) (es : List Text) : render rooted es = root rooted ↔ (render rooted es).length = (root rooted).length := by
  obtain ⟨t, h⟩ := render_root rooted es
  rw [h]; simp
theorem low_le (rooted : Bool) (es : List Text) : low rooted es ≤ (render rooted es).length := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    rw [low]; split
    · exact Nat.le_refl _
    · rw [render, List.length_append, List.length_append]; omega
theorem root_le_low (rooted : Bool) (es : List Text) : (root rooted).length ≤ low rooted es := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    rw [low]; split
    · exact render_least ..
    · exact ih

/-- How the loop of a model moves. The state has the position in the path, the
length that must stay, and the bytes in the buffer with the number in use. -/
structure Moves {S R : Type} (s : Text) (rooted : Bool) (run : Nat → Bool → Bool → Int → Int → Bool → Int → R → S) (at_ : Text → Int → R)
    (done : Text → S) : Prop where
  skip : ∀ (f r d w : Nat) (b : Text), s[r]? = some 47#8 →
    run (f + 1) false false r d rooted s.length (at_ b w) = run f false false (r + 1 : Nat) d rooted s.length (at_ b w)
  dot : ∀ (f r d w : Nat) (b : Text), s[r]? = some 46#8 → (s[r + 1]? = none ∨ s[r + 1]? = some 47#8) →
    run (f + 1) false false r d rooted s.length (at_ b w) = run f false false (r + 1 : Nat) d rooted s.length (at_ b w)
  up : ∀ (f r d w : Nat) (b : Text), s[r]? = some 46#8 → s[r + 1]? = some 46#8 → (s[r + 2]? = none ∨ s[r + 2]? = some 47#8) → d < w + 1 → w + 1 ≤ s.length →
    run (f + 1) false false r d rooted s.length (at_ b (w + 1 : Nat)) = run f false true (r + 2 : Nat) d rooted s.length (at_ b w)
  stay : ∀ (f r d w : Nat) (b : Text), s[r]? = some 46#8 → s[r + 1]? = some 46#8 → (s[r + 2]? = none ∨ s[r + 2]? = some 47#8) → w ≤ d → rooted = true →
    run (f + 1) false false r d rooted s.length (at_ b w) = run f false false (r + 2 : Nat) d rooted s.length (at_ b w)
  first : ∀ (f r d : Nat) (b : Text), s[r]? = some 46#8 → s[r + 1]? = some 46#8 → (s[r + 2]? = none ∨ s[r + 2]? = some 47#8) → rooted = false →
    run (f + 1) false false r d rooted s.length (at_ b (0 : Nat)) = run f false false (r + 2 : Nat) (2 : Nat) rooted s.length (at_ [46#8, 46#8] (2 : Nat))
  parent : ∀ (f r d w : Nat) (b : Text), s[r]? = some 46#8 → s[r + 1]? = some 46#8 → (s[r + 2]? = none ∨ s[r + 2]? = some 47#8) → w ≤ d → rooted = false → 0 < w →
    w ≤ b.length → w + 2 < s.length →
    run (f + 1) false false r d rooted s.length (at_ b w) = run f false false (r + 2 : Nat) (w + 3 : Nat) rooted s.length (at_ (b.take w ++ [47#8, 46#8, 46#8]) (w + 3 : Nat))
  start : ∀ (f r d w : Nat) (b : Text) (c : BitVec 8), s[r]? = some c → c ≠ 47#8 → (c = 46#8 → s[r + 1]? ≠ none ∧ s[r + 1]? ≠ some 47#8 ∧ (s[r + 1]? = some 46#8 → s[r + 2]? ≠ none ∧ s[r + 2]? ≠ some 47#8)) →
    w = (root rooted).length → run (f + 1) false false r d rooted s.length (at_ b w) = run f true false r d rooted s.length (at_ b w)
  split : ∀ (f r d w : Nat) (b : Text) (c : BitVec 8), s[r]? = some c → c ≠ 47#8 → (c = 46#8 → s[r + 1]? ≠ none ∧ s[r + 1]? ≠ some 47#8 ∧ (s[r + 1]? = some 46#8 → s[r + 2]? ≠ none ∧ s[r + 2]? ≠ some 47#8)) →
    w ≠ (root rooted).length → w ≤ b.length → w < s.length →
    run (f + 1) false false r d rooted s.length (at_ b w) = run f true false r d rooted s.length (at_ (b.take w ++ [47#8]) (w + 1 : Nat))
  copy : ∀ (f r d w : Nat) (b : Text) (c : BitVec 8), s[r]? = some c → c ≠ 47#8 → w ≤ b.length → w < s.length →
    run (f + 1) true false r d rooted s.length (at_ b w) = run f true false (r + 1 : Nat) d rooted s.length (at_ (b.take w ++ [c]) (w + 1 : Nat))
  copied : ∀ (f r d w : Nat) (b : Text), (s[r]? = none ∨ s[r]? = some 47#8) → r ≤ s.length →
    run (f + 1) true false r d rooted s.length (at_ b w) = run f false false r d rooted s.length (at_ b w)
  back : ∀ (f r d w : Nat) (b : Text) (c : BitVec 8), d < w + 1 → b[w + 1]? = some c → c ≠ 47#8 → w + 1 ≤ s.length →
    run (f + 1) false true r d rooted s.length (at_ b (w + 1 : Nat)) = run f false true r d rooted s.length (at_ b w)
  stop : ∀ (f r d w : Nat) (b : Text), (w ≤ d ∨ b[w]? = some 47#8) →
    run (f + 1) false true r d rooted s.length (at_ b w) = run f false false r d rooted s.length (at_ b w)
  ends : ∀ (f d w : Nat) (b : Text), w ≤ b.length →
    run (f + 1) false false s.length d rooted s.length (at_ b w) = done (orDot (b.take w))

section
variable {S R : Type} {s : Text} {rooted : Bool} {run : Nat → Bool → Bool → Int → Int → Bool → Int → R → S} {at_ : Text → Int → R}
  {done : Text → S} (moves : Moves s rooted run at_ done)
include moves

/-- Copying an element. -/
theorem copies (t : Text) (r d : Nat) (ht : s.drop r = t) (b : Text) (w : Nat) (hw : w ≤ b.length) (hr : w ≤ r) (big : r ≤ s.length) (f : Nat) (hf : (element t).length < f) :
    ∃ b', b'.take (w + (element t).length) = b.take w ++ element t ∧ w + (element t).length ≤ b'.length ∧
      run f true false r d rooted s.length (at_ b w) =
        run (f - (element t).length - 1) false false (r + (element t).length : Nat) d rooted s.length (at_ b' (w + (element t).length : Nat)) := by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  induction t generalizing r b w f with
  | nil =>
    refine ⟨b, by simp [element], by simpa [element] using hw, ?_⟩
    rw [moves.copied _ _ _ _ _ (.inl (List.getElem?_eq_none (List.drop_eq_nil_iff.mp ht))) big]; simp [element]
  | cons c t ih =>
    have at0 : s[r]? = some c := by rw [← List.head?_drop, ht]; rfl
    have lt : r < s.length := (List.getElem?_eq_some_iff.mp at0).1
    by_cases h : c = 47#8
    · refine ⟨b, by simp [element, h], by simpa [element, h] using hw, ?_⟩
      rw [moves.copied _ _ _ _ _ (.inr (h ▸ at0)) (by omega)]; simp [element, h]
    · rw [element_some _ h] at hf ⊢
      simp only [List.length_cons] at hf ⊢
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      have next : s.drop (r + 1) = t := by rw [← List.drop_drop, ht]; rfl
      obtain ⟨b', e1, e2, e3⟩ := ih (r + 1) next (b.take w ++ [c]) (w + 1) (by simp; omega) (by omega) (by omega) f (by omega)
      refine ⟨b', ?_, by omega, ?_⟩
      · rw [show w + ((element t).length + 1) = w + 1 + (element t).length by omega, e1, List.take_of_length_le (by simp; omega)]; simp
      · rw [moves.copy _ _ _ _ _ _ at0 h hw (by omega), e3]
        congr 2 <;> first | omega | (congr 1; omega) | rfl

/-- Taking back an element, `e`, that follows `a`. -/
theorem takes (a sep e b : Text) (r d : Nat) (slash : 47#8 ∉ e) (hs : sep = [] ∧ a.length ≤ d ∨ sep = [47#8]) (hd : d ≤ a.length)
    (k : Nat) (hk : k < (sep ++ e).length) (long : a.length + (sep ++ e).length ≤ s.length) (hb : ∃ t, b = a ++ sep ++ e ++ t) (f : Nat) (hf : k < f) :
    run f false true r d rooted s.length (at_ b (a.length + k : Nat)) = run (f - k - 1) false false r d rooted s.length (at_ b a.length) := by
  obtain ⟨t, hb⟩ := hb
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  induction k generalizing f with
  | zero =>
    rw [moves.stop _ _ _ _ _ ?_]; · simp
    rcases hs with ⟨_, h⟩ | h
    · left; omega
    · right; rw [hb, h]; simp
  | succ k ih =>
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have some : ∃ c, b[a.length + k + 1]? = some c ∧ c ≠ 47#8 := by
      rw [hb]
      rcases hs with ⟨h, _⟩ | h
      · subst h
        simp only [List.nil_append] at hk
        refine ⟨e[k + 1], ?_, fun x => slash (x ▸ List.getElem_mem _)⟩
        rw [List.append_nil, List.append_assoc, Nat.add_assoc, List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]
        simp [Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk]
      · subst h
        simp only [List.length_append, List.length_cons, List.length_nil] at hk
        refine ⟨e[k], ?_, fun x => slash (x ▸ List.getElem_mem _)⟩
        rw [List.append_assoc, List.append_assoc, Nat.add_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.cons_append, List.getElem?_cons_succ,
          List.nil_append, List.getElem?_append_left (by omega), List.getElem?_eq_getElem]
    obtain ⟨c, hc, ne⟩ := some
    rw [show a.length + (k + 1) = a.length + k + 1 by omega, moves.back _ _ _ _ _ c (by omega) hc ne (by omega), ih (by omega) f (by omega)]
    congr 1; omega

omit moves in
theorem element_nil (t : Text) : element t = [] ↔ (t[0]? = none ∨ t[0]? = some 47#8) := by
  cases t with
  | nil => simp [element]
  | cons c t =>
    by_cases h : c = 47#8
    · simp [element, h]
    · rw [element_some _ h]; simpa using h

omit moves in
theorem render_put (r : Bool) (es : List Text) (e : Text) (b : Text) (w : Nat) (hb : b.take w = render r es) (hr : render r es ≠ root r) :
    b.take w ++ [47#8] ++ e = render r (e :: es) := by rw [render, if_neg hr, hb]

/-- The whole loop. -/
theorem loops (n : Nat) (es : List Text) (t : Text) (r : Nat) (ht : s.drop r = t) (big : r ≤ s.length) (hn : t.length ≤ n) (b : Text)
    (hb : b.take (render rooted es).length = render rooted es) (good : Good rooted es) (room : (render rooted es).length ≤ r)
    (free : t[0]? = none ∨ t[0]? = some 47#8 ∨ render rooted es = root rooted ∨ (render rooted es).length + 1 ≤ r)
    (f : Nat) (hf : 6 * t.length + (render rooted es).length + 1 ≤ f) :
    run f false false r (low rooted es) rooted s.length (at_ b (render rooted es).length) = done (orDot (render rooted (walk rooted n es t))) := by
  have hw : (render rooted es).length ≤ b.length := by have := congrArg List.length hb; rw [List.length_take] at this; omega
  have finish (f : Nat) (hf : 0 < f) (e : t = []) :
      run f false false r (low rooted es) rooted s.length (at_ b (render rooted es).length) = done (orDot (render rooted es)) := by
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have : r = s.length := by rw [e, List.drop_eq_nil_iff] at ht; omega
    rw [this, moves.ends _ _ _ _ hw, hb]
  induction n generalizing es t r b f with
  | zero => exact finish _ (by omega) (List.eq_nil_of_length_eq_zero (by omega))
  | succ n ih =>
    match t with
    | [] => exact finish _ (by omega) rfl
    | c :: t =>
    clear finish
    have ix (i : Nat) : s[r + i]? = (c :: t)[i]? := by rw [← ht, List.getElem?_drop]
    have at0 : s[r]? = some c := ix 0
    have lt : r < s.length := (List.getElem?_eq_some_iff.mp at0).1
    have size : r + (t.length + 1) = s.length := by have := congrArg List.length ht; simp at this; omega
    simp only [List.length_cons] at hf hn
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have next : s.drop (r + 1) = t := by rw [← List.drop_drop, ht]; rfl
    -- What remains to be shown once the element is done.
    have go (es' : List Text) (j : Nat) (t' : Text) (h1 : s.drop (r + j) = t') (h2 : t'.length + j = t.length + 1) (_ : 0 < j) (b' : Text)
        (h3 : b'.take (render rooted es').length = render rooted es') (h4 : Good rooted es') (h5 : (render rooted es').length ≤ r + j)
        (h6 : t'[0]? = none ∨ t'[0]? = some 47#8 ∨ render rooted es' = root rooted ∨ (render rooted es').length + 1 ≤ r + j) (g : Nat)
        (h7 : 6 * t'.length + (render rooted es').length + 1 ≤ g) :
        run g false false (r + j : Nat) (low rooted es') rooted s.length (at_ b' (render rooted es').length) = done (orDot (render rooted (walk rooted n es' t'))) := by
      refine ih es' t' (r + j) h1 (by omega) (by omega) b' h3 h4 h5 h6 g h7 (by have := congrArg List.length h3; rw [List.length_take] at this; omega) ?_
      intro f hf e
      have hw' : (render rooted es').length ≤ b'.length := by have := congrArg List.length h3; rw [List.length_take] at this; omega
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      have : r + j = s.length := by rw [e] at h2; simp at h2; omega
      rw [this, moves.ends _ _ _ _ hw', h3]
    rw [walk]
    by_cases slash : c = 47#8
    · rw [if_pos slash, moves.skip _ _ _ _ _ (slash ▸ at0)]
      exact go es 1 t next (by omega) (by omega) b hb good (by omega) (.inr (.inr (.inr (by omega)))) f (by omega)
    rw [if_neg slash, element_some _ slash, rest_some _ slash]
    have len := rest_length t
    have after : s.drop (r + (1 + (element t).length)) = rest t := by
      rw [← Nat.add_assoc, ← List.drop_drop, next]
      have := List.drop_left (l₁ := element t) (l₂ := rest t); rwa [element_rest] at this
    by_cases one : c = 46#8 ∧ element t = []
    · -- a dot
      obtain ⟨c1, e1⟩ := one
      have : s[r + 1]? = none ∨ s[r + 1]? = some 47#8 := by rw [ix 1]; exact (element_nil t).mp e1
      rw [moves.dot _ _ _ _ _ (c1 ▸ at0) this, e1, c1]
      rw [e1] at after len
      exact go es 1 (rest t) after (by simp at len; omega) (by omega) b hb good (by omega) (by rcases rest_starts t with h | h <;> simp [h]) f (by simp at len; omega)
    by_cases two : c = 46#8 ∧ element t = [46#8]
    · -- two dots
      obtain ⟨c1, e1⟩ := two
      obtain ⟨t2, rfl⟩ : ∃ t2, t = 46#8 :: t2 := by
        cases t with
        | nil => simp [element] at e1
        | cons x t =>
          by_cases h : x = 47#8
          · simp [element, h] at e1
          · rw [element_some _ h] at e1; exact ⟨t, by simp at e1; rw [e1.1]⟩
      have e2 : element t2 = [] := by rw [element_some _ (by decide)] at e1; simpa using e1
      have h1 : s[r + 1]? = some 46#8 := ix 1
      have h2 : s[r + 2]? = none ∨ s[r + 2]? = some 47#8 := by rw [ix 2]; exact (element_nil t2).mp e2
      rw [e1, c1]
      rw [e1] at after len
      simp only [List.length_cons, List.length_nil] at after len hf size hn
      have starts : ∀ P Q : Prop, (rest (46#8 :: t2))[0]? = none ∨ (rest (46#8 :: t2))[0]? = some 47#8 ∨ P ∨ Q := fun _ _ => by
        rcases rest_starts (46#8 :: t2) with h | h <;> simp [h]
      match es, good with
      | [], _ =>
        cases hr : rooted with
        | true =>
          subst hr
          rw [moves.stay _ _ _ _ _ (c1 ▸ at0) h1 h2 (by simp [low, render]) rfl]
          exact go [] 2 _ after (by simp; omega) (by omega) b hb trivial (by omega) (starts _ _) f (by omega)
        | false =>
          subst hr
          have := moves.first f r (low false []) b (c1 ▸ at0) h1 h2 rfl
          rw [show ((render false []).length : Int) = ((0 : Nat) : Int) from rfl, this]
          exact go [[46#8, 46#8]] 2 _ after (by simp; omega) (by omega) [46#8, 46#8] (by decide) (by simp [Good, Plain]) (by simp [render, root]) (starts _ _) f
            (by simp [render, root] at hf ⊢; omega)
      | x :: xs, good =>
        by_cases ex : x = [46#8, 46#8]
        · have hr := (good.2.1 ex).1
          subst hr
          have pos : 0 < (render false (x :: xs)).length := by rw [render, ex]; simp only [List.length_append, List.length_cons]; omega
          have isLow : low false (x :: xs) = (render false (x :: xs)).length := by rw [low, if_pos ex]
          have fr : (render false (x :: xs)).length + 1 ≤ r := by
            rcases free with h | h | h | h
            · simp at h
            · simp [slash] at h
            · rw [h] at pos; simp [root] at pos
            · exact h
          rw [moves.parent _ _ _ _ _ (c1 ▸ at0) h1 h2 (by omega) rfl pos hw (by omega)]
          have e : put false (x :: xs) [46#8, 46#8] = [46#8, 46#8] :: x :: xs := by unfold put; simp [ex]
          have ne : render false (x :: xs) ≠ root false := fun h => absurd pos (by rw [h]; decide)
          have whole : render false ([46#8, 46#8] :: x :: xs) = render false (x :: xs) ++ [47#8, 46#8, 46#8] := by rw [render, if_neg ne]; simp
          have l : (render false ([46#8, 46#8] :: x :: xs)).length = (render false (x :: xs)).length + 3 := by rw [whole]; simp
          have lo : low false ([46#8, 46#8] :: x :: xs) = (render false (x :: xs)).length + 3 := by rw [low, if_pos rfl, l]
          have := go ([46#8, 46#8] :: x :: xs) 2 _ after (by simp; omega) (by omega) ((b.take (render false (x :: xs)).length) ++ [47#8, 46#8, 46#8])
            (by rw [hb, ← whole, List.take_length]) (by rw [← e]; exact good_put good (by simp) (by simp)) (by omega) (starts _ _) f (by omega)
          rw [lo, l] at this
          rw [this, e]
        · have lo : low rooted (x :: xs) = low rooted xs := by rw [low, if_neg ex]
          have e : put rooted (x :: xs) [46#8, 46#8] = xs := by unfold put; simp [ex]
          have ll := low_le rooted xs
          have some : 0 < x.length := List.length_pos_iff.mpr good.1.1
          rw [lo, e]
          generalize hs : (if render rooted xs = root rooted then ([] : Text) else [47#8]) = sep
          have whole : render rooted (x :: xs) = render rooted xs ++ (sep ++ x) := by rw [render, hs, List.append_assoc]
          have l : (render rooted (x :: xs)).length = (render rooted xs).length + ((sep ++ x).length - 1) + 1 := by
            rw [whole, List.length_append (as := render rooted xs)]; simp only [List.length_append]; omega
          have st := takes moves (render rooted xs) sep x b (r + 2) (low rooted xs) good.1.2.1
            (by
              by_cases h : render rooted xs = root rooted
              · rw [if_pos h] at hs; exact .inl ⟨hs.symm, by rw [h]; exact root_le_low ..⟩
              · rw [if_neg h] at hs; exact .inr hs.symm) ll ((sep ++ x).length - 1) (by simp only [List.length_append]; omega) (by omega)
            ⟨b.drop (render rooted (x :: xs)).length, by
              rw [List.append_assoc (render rooted xs), ← whole]
              have := (List.take_append_drop (render rooted (x :: xs)).length b).symm
              rwa [hb] at this⟩ f (by omega)
          rw [l] at hf room hb ⊢
          rw [moves.up _ _ _ _ _ (c1 ▸ at0) h1 h2 (by omega) (by omega), st]
          have hb' : b.take (render rooted xs).length = render rooted xs := by
            have := congrArg (List.take (render rooted xs).length) hb
            rwa [List.take_take, Nat.min_eq_left (by omega), whole, List.take_left] at this
          exact go xs 2 _ after (by simp; omega) (by omega) b hb' good.2.2 (by omega) (starts _ _) _ (by omega)
    · -- another element
      have e : put rooted es (c :: element t) = (c :: element t) :: es := by
        unfold put
        rw [if_neg (by intro h; simp at h; exact one h), if_neg (by intro h; simp at h; exact two h)]
      have normal : c = 46#8 → s[r + 1]? ≠ none ∧ s[r + 1]? ≠ some 47#8 ∧ (s[r + 1]? = some 46#8 → s[r + 2]? ≠ none ∧ s[r + 2]? ≠ some 47#8) := by
        intro h
        have a := fun x => one ⟨h, (element_nil t).mpr x⟩
        rw [ix 1, ix 2]
        refine ⟨fun x => a (.inl x), fun x => a (.inr x), fun x => ?_⟩
        cases t with
        | nil => simp at x
        | cons y t =>
          simp at x; subst x
          have := fun x => two ⟨h, by rw [element_some _ (by decide), (element_nil t).mpr x]⟩
          exact ⟨fun x => this (.inl x), fun x => this (.inr x)⟩
      have low' : low rooted ((c :: element t) :: es) = low rooted es := by
        rw [low, if_neg (by intro h; simp at h; exact two h)]
      have good' : Good rooted ((c :: element t) :: es) := by
        rw [← e]; refine good_put good (by simp) ?_
        rw [← element_some _ slash]; exact element_slash _
      have whole0 : s.drop r = c :: t := ht
      have ec : element (c :: t) = c :: element t := element_some _ slash
      have fin (b1 : Text) (w1 : Nat) (hw1 : w1 ≤ b1.length) (hr1 : w1 ≤ r) (same : b1.take w1 ++ (c :: element t) = render rooted ((c :: element t) :: es))
          (hf : 6 * (t.length + 1) + w1 ≤ f + 1) :
          run f true false r (low rooted es) rooted s.length (at_ b1 w1) = done (orDot (render rooted (walk rooted n (put rooted es (c :: element t)) (rest t)))) := by
        obtain ⟨b2, p1, p2, p3⟩ := copies moves (c :: t) r (low rooted es) whole0 b1 w1 hw1 hr1 big f (by rw [ec]; simp; omega)
        have l : (render rooted ((c :: element t) :: es)).length = w1 + (element (c :: t)).length := by
          rw [← same, ec, List.length_append, List.length_take]; omega
        rw [p3, e]
        have := go ((c :: element t) :: es) (element (c :: t)).length (rest t) (by rw [ec, List.length_cons, Nat.add_comm (element t).length]; exact after)
          (by rw [ec]; simp; omega) (by rw [ec]; simp) b2 (by rw [l, p1, ec, same]) good' (by omega) (by rcases rest_starts t with h | h <;> simp [h])
          (f - (element (c :: t)).length - 1) (by rw [l, ec]; simp only [List.length_cons]; omega)
        rw [low', l] at this
        exact this
      by_cases isRoot : render rooted es = root rooted
      · rw [moves.start _ _ _ _ _ c at0 slash normal (by rw [isRoot])]
        exact fin b _ hw room (by rw [render, if_pos isRoot, hb]; simp) (by omega)
      · have fr : (render rooted es).length + 1 ≤ r := by
          rcases free with h | h | h | h
          · simp at h
          · simp [slash] at h
          · exact absurd h isRoot
          · exact h
        rw [moves.split _ _ _ _ _ c at0 slash normal (fun h => isRoot ((render_is_root ..).mpr h)) hw (by omega)]
        exact fin _ _ (by simp; omega) fr (by rw [List.take_of_length_le (by simp; omega)]; exact render_put _ _ _ _ _ hb isRoot) (by omega)
end

/-- path.Clean returns `clean`. -/
theorem cleans {S R : Type} (s : Text) (some : s ≠ []) (run : Nat → Bool → Bool → Int → Int → Bool → Int → R → S) (at_ : Text → Int → R)
    (done : Text → S) (moves : Moves s (s[0]? == .some 47#8) run at_ done) (whole : Nat → S)
    (h1 : s[0]? = .some 47#8 → ∀ f, whole f = run f false false (1 : Nat) (1 : Nat) (s[0]? == .some 47#8) s.length (at_ [47#8] (1 : Nat)))
    (h2 : s[0]? ≠ .some 47#8 → ∀ f, whole f = run f false false (0 : Nat) (0 : Nat) (s[0]? == .some 47#8) s.length (at_ [] (0 : Nat)))
    (f : Nat) (hf : 6 * s.length + 2 ≤ f) : whole f = done (clean s) := by
  obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil some
  by_cases h : c = 47#8
  · subst h
    have := loops moves t.length [] t 1 rfl (by simp) (Nat.le_refl _) [47#8] (by simp [render, root]) trivial (by simp [render, root])
      (.inr (.inr (.inl (by simp [render])))) f (by simp [render, root] at hf ⊢; omega)
    rw [h1 rfl]
    refine Eq.trans ?_ (this.trans ?_)
    · simp [low, render, root]
    · simp [clean, walk]
  · have hr : ((c :: t)[0]? == .some 47#8) = false := by simpa using h
    have := loops moves (c :: t).length [] (c :: t) 0 rfl (by simp) (Nat.le_refl _) [] (by simp only [hr]; simp [render, root]) trivial (by simp only [hr]; simp [render, root])
      (.inr (.inr (.inl (by simp [render])))) f (by simp only [hr]; simp [render, root] at hf ⊢; omega)
    rw [h2 (by simpa using h)]
    refine Eq.trans ?_ (this.trans ?_)
    · simp only [hr]; simp [low, render, root]
    · simp [clean]

theorem clean_nil : clean [] = [46#8] := rfl

/-! ### Rules about the result -/

theorem clean_some (s : Text) : clean s ≠ [] := by
  rw [clean, orDot]; split
  · simp
  · assumption

theorem clean_rooted (s : Text) (h : s[0]? = some 47#8) : ∃ es, Good true es ∧ clean s = render true es := by
  have e : (s[0]? == some 47#8) = true := by simpa using h
  refine ⟨_, good_walk s.length s (es := []) trivial, ?_⟩
  obtain ⟨t, ht⟩ := render_root true (walk true s.length [] s)
  rw [clean, e, orDot, if_neg (by rw [ht]; simp [root])]
theorem clean_root (s : Text) (h : s[0]? = some 47#8) : ∃ t, clean s = 47#8 :: t := by
  obtain ⟨es, _, e⟩ := clean_rooted s h
  obtain ⟨t, ht⟩ := render_root true es
  exact ⟨t, by rw [e, ht]; rfl⟩

theorem put_length (rooted : Bool) (es : List Text) (e : Text) (some : e ≠ []) : (render rooted (put rooted es e)).length ≤
    (render rooted es).length + e.length + (if render rooted es = root rooted then 0 else 1) := by
  unfold put
  have more (x : Text) (xs : List Text) : (render rooted (x :: xs)).length = (render rooted xs).length + x.length + (if render rooted xs = root rooted then 0 else 1) := by
    rw [render]; split <;> simp <;> omega
  split
  · omega
  · split
    · next h =>
      match es with
      | [] => 
        cases rooted
        · subst h; simp [render, root]
        · simp only [if_true]; omega
      | x :: xs =>
        simp only
        split
        · split
          · omega
          · rw [more, h]; omega
        · have := more x xs; omega
    · rw [more]; omega

theorem walk_length (rooted : Bool) (n : Nat) (es : List Text) (s : Text) : (render rooted (walk rooted n es s)).length ≤
    (render rooted es).length + s.length + (if render rooted es = root rooted ∨ s[0]? = none ∨ s[0]? = some 47#8 then 0 else 1) := by
  induction n generalizing es s with
  | zero => rw [walk]; omega
  | succ n ih =>
    match s with
    | [] => rw [walk]; omega
    | c :: s =>
      rw [walk]; split
      · next h =>
        have := ih es s
        rw [if_pos (by simp [h])]
        simp only [List.length_cons]; split at this <;> omega
      · next h =>
        have a := ih (put rooted es (element (c :: s))) (rest (c :: s))
        have b := put_length rooted es (element (c :: s)) (by rw [element_some _ h]; simp)
        have l := rest_length (c :: s)
        rw [if_pos (.inr (rest_starts _))] at a
        by_cases e : render rooted es = root rooted
        · rw [if_pos e] at b; omega
        · rw [if_neg e] at b
          rw [if_neg (by simp [e, h])]; omega

theorem clean_length (s : Text) : (clean s).length ≤ s.length ∨ (clean s).length = 1 := by
  have := walk_length (s[0]? == some 47#8) s.length [] s
  rw [if_pos (.inl rfl)] at this
  rw [clean, orDot]; split
  · exact .inr rfl
  · cases s with
    | nil => left; simp [render, root, walk]
    | cons c s =>
      by_cases h : c = 47#8
      · subst h
        -- The first slash is the root.
        left
        have w : walk true (s.length + 1) [] (47#8 :: s) = walk true s.length [] s := rfl
        have := walk_length true s.length [] s
        rw [if_pos (.inl rfl)] at this
        simp only [List.length_cons, List.getElem?_cons_zero, beq_self_eq_true, w]
        simp [render, root] at this ⊢; omega
      · have e : ((c :: s)[0]? == some 47#8) = false := by simpa using h
        rw [e] at this ⊢
        left; simp [render, root] at this ⊢; omega

/-- Elements in order, each followed by a slash. -/
def row (es : List Text) : Text := (es.map (· ++ [47#8])).flatten

theorem render_row (es : List Text) (some : es ≠ []) (each : ∀ e ∈ es, e ≠ []) : render true es ++ [47#8] = 47#8 :: row es.reverse := by
  induction es with
  | nil => exact absurd rfl some
  | cons e es ih =>
    by_cases h : es = []
    · subst h; simp [render, root, row]
    · have ne : render true es ≠ root true := by
        obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil h
        intro e
        have := congrArg List.length e
        have l := render_least true xs
        have := List.length_pos_iff.mpr (each x (by simp))
        rw [render] at *; simp at *; omega
      have := ih h (fun x m => each x (List.mem_cons_of_mem _ m))
      rw [render, if_neg ne, this]
      simp [row]

/-- A part between two slashes that holds no slash is an element. -/
theorem between (l : List Text) (slash : ∀ e ∈ l, 47#8 ∉ e) (a m b : Text) (hm : 47#8 ∉ m)
    (h : a ++ 47#8 :: (m ++ 47#8 :: b) = 47#8 :: row l) : m ∈ l := by
  have split : ∀ (x y x' y' : Text), 47#8 ∉ x → 47#8 ∉ y → x ++ 47#8 :: x' = y ++ 47#8 :: y' → x = y ∧ x' = y' := by
    intro x
    induction x with
    | nil =>
      intro y x' y' _ hy h
      cases y with
      | nil => exact ⟨rfl, by simpa using h⟩
      | cons c y => simp at h; simp [← h.1] at hy
    | cons c x ih =>
      intro y x' y' hx hy h
      cases y with
      | nil => simp at h; simp [h.1] at hx
      | cons d y =>
        simp at h hx hy
        have := ih y x' y' hx.2 hy.2 h.2
        exact ⟨by rw [h.1, this.1], this.2⟩
  induction l generalizing a with
  | nil =>
    have := congrArg List.length h
    simp [row] at this; omega
  | cons e l ih =>
    have he := slash e (by simp)
    have r : row (e :: l) = e ++ 47#8 :: row l := by simp [row]
    cases a with
    | nil =>
      rw [r] at h
      have := split m e b (row l) hm he (by simpa using h)
      simp [this.1]
    | cons c a =>
      rw [r] at h
      simp only [List.cons_append, List.cons.injEq] at h
      -- The first slash of the rest is the end of `e` or comes later.
      obtain ⟨a', ha⟩ : ∃ a', a ++ 47#8 :: (m ++ 47#8 :: b) = e ++ (a' ++ 47#8 :: (m ++ 47#8 :: b)) := by
        rcases Nat.lt_or_ge a.length e.length with lt | ge
        · exfalso
          have := congrArg (·[a.length]?) h.2
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, List.getElem?_append_left lt] at this
          exact he (List.mem_of_getElem? this.symm)
        · have pre : a.take e.length = e := by
            have := congrArg (List.take e.length) h.2
            rwa [List.take_append_of_le_length ge, List.take_left] at this
          exact ⟨a.drop e.length, by conv => lhs; rw [← List.take_append_drop e.length a, pre]
                                     simp⟩
      rw [ha] at h
      exact List.mem_cons_of_mem _ (ih (fun x m => slash x (List.mem_cons_of_mem _ m)) a' (List.append_cancel_left h.2))

/-- What is not between two slashes of the result for a path with a root. -/
theorem clean_between (s : Text) (h : s[0]? = some 47#8) (a m b : Text) (hm : m = [46#8] ∨ m = [46#8, 46#8]) :
    clean s ++ [47#8] ≠ a ++ 47#8 :: (m ++ 47#8 :: b) := by
  intro e
  obtain ⟨es, good, he⟩ := clean_rooted s h
  have plain : ∀ x ∈ es, Plain x ∧ x ≠ [46#8, 46#8] := by
    clear he
    induction es with
    | nil => simp
    | cons x xs ih =>
      intro y hy
      rcases List.mem_cons.mp hy with h | h
      · subst h; exact ⟨good.1, fun e => absurd (good.2.1 e).1 (by simp)⟩
      · exact ih good.2.2 y h
  by_cases n : es = []
  · subst n
    rw [he] at e
    have := congrArg List.length e
    rcases hm with h | h <;> subst h <;> simp [render, root] at this <;> omega
  · rw [he, render_row es n fun x m => (plain x m).1.1] at e
    have := between es.reverse (fun x hx => (plain x (List.mem_reverse.mp hx)).1.2.1) a m b (by rcases hm with h | h <;> simp [h]) e.symm
    have := plain m (List.mem_reverse.mp this)
    rcases hm with h | h
    · exact this.1.2.2 h
    · exact this.2 h
theorem clean_slashes (s : Text) (h : s[0]? = some 47#8) (a b : Text) : clean s ≠ a ++ 47#8 :: 47#8 :: b := by
  intro e
  obtain ⟨es, good, he⟩ := clean_rooted s h
  have plain : ∀ x ∈ es, Plain x := by
    clear he
    induction es with
    | nil => simp
    | cons x xs ih =>
      intro y hy
      rcases List.mem_cons.mp hy with h | h
      · subst h; exact good.1
      · exact ih good.2.2 y h
  by_cases n : es = []
  · subst n
    rw [he] at e
    have := congrArg List.length e
    simp [render, root] at this; omega
  · have r := render_row es n fun x m => (plain x m).1
    rw [← he, e] at r
    have := between es.reverse (fun x hx => (plain x (List.mem_reverse.mp hx)).2.1) a [] (b ++ [47#8]) (by simp) (by simpa using r)
    exact (plain _ (List.mem_reverse.mp this)).1 rfl
theorem no_parent (s : Text) (h : s[0]? = some 47#8) : ¬ [47#8, 46#8, 46#8, 47#8] <:+: clean s ++ [47#8] := fun ⟨a, b, e⟩ =>
  clean_between s h a [46#8, 46#8] b (.inr rfl) (by rw [← e]; simp)
theorem no_dot (s : Text) (h : s[0]? = some 47#8) : ¬ [47#8, 46#8, 47#8] <:+: clean s ++ [47#8] := fun ⟨a, b, e⟩ =>
  clean_between s h a [46#8] b (.inl rfl) (by rw [← e]; simp)
theorem no_parent_inside (s : Text) (h : s[0]? = some 47#8) : ¬ [47#8, 46#8, 46#8, 47#8] <:+: clean s := fun x =>
  no_parent s h (x.trans (List.prefix_append ..).isInfix)
theorem no_dot_inside (s : Text) (h : s[0]? = some 47#8) : ¬ [47#8, 46#8, 47#8] <:+: clean s := fun x =>
  no_dot s h (x.trans (List.prefix_append ..).isInfix)
theorem no_slashes (s : Text) (h : s[0]? = some 47#8) : ¬ [47#8, 47#8] <:+: clean s := fun ⟨a, b, e⟩ =>
  clean_slashes s h a b (by rw [← e]; simp)

/-- What the result for a path with a root does not contain. -/
def absent : Array Name := #[``no_parent, ``no_dot, ``no_parent_inside, ``no_dot_inside, ``no_slashes]

/-- What a search returns for a text that is not there, given what is known about
the search in general. -/
theorem missing {r : Int} {xs ys : Text} {Q : Nat → Prop} (spec : (r = -1 ∧ ¬ ys <:+: xs) ∨ ∃ i : Nat, r = i ∧ i + ys.length ≤ xs.length ∧ ys <:+: xs ∧ Q i)
    (h : ¬ ys <:+: xs) : r = -1 := by
  rcases spec with ⟨e, _⟩ | ⟨_, _, _, m, _⟩
  · exact e
  · exact absurd m h

/-! The ways in which a rule can say that a path starts with a slash. -/

theorem root_take {s : Text} (h : s.take 1 = [47#8]) : s[0]? = some 47#8 := by
  cases s with
  | nil => simp at h
  | cons c s => simpa using h
theorem root_byte {s : Text} (h : s[Int.toNat 0]?.getD 0#8 = 47#8) : s[0]? = some 47#8 := by
  cases s with
  | nil => simp at h
  | cons c s => simpa using h
theorem root_number {s : Text} (h : (s[Int.toNat 0]?.getD 0#8).toNat = 47) : s[0]? = some 47#8 :=
  root_byte (BitVec.eq_of_toNat_eq h)

theorem clean_byte (s : Text) (h : s[0]? = some 47#8) : (clean s)[Int.toNat 0]?.getD 0#8 = 47#8 := by
  obtain ⟨t, e⟩ := clean_root s h
  rw [e]; rfl
theorem clean_number (s : Text) (h : s[0]? = some 47#8) : ((clean s)[Int.toNat 0]?.getD 0#8).toNat = 47 := by
  rw [clean_byte s h]; rfl
theorem clean_empty (s : Text) (h : s.length = 0) : clean s = [46#8] := by
  rw [List.length_eq_zero_iff.mp h]; rfl

/-- Add what is known about the results. -/
elab "path_facts" : tactic => do
  let mut found := false
  let all ← allTerms
  for e in all do
    let (``clean, #[s]) := e.getAppFnArgs | continue
    if s.hasLooseBVars then continue
    found := true
    learn (return mkApp (mkConst ``clean_length) s)
    learn (return mkApp (mkConst ``clean_some) s)
    let s' ← withMainContext <| Term.exprToSyntax s
    if let some (_, empty) ← try withMainContext <| some <$> proof (← `(($s' : Text).length = 0)) `(tactic| first | omega | simp_all) catch _ => pure none then
      learn (return mkApp2 (mkConst ``clean_empty) s empty)
    let root ← try withMainContext <| some <$> proof (← `(($s' : Text)[0]? = some 47#8)) `(tactic| first
      | assumption | rfl | (simp; done) | (apply root_take; assumption) | (apply root_number; assumption)
      | (apply root_byte; first | assumption | simp_all)) catch _ => pure none
    let some (_, root) := root | continue
    learn (return mkApp2 (mkConst ``clean_root) s root)
    learn (return mkApp2 (mkConst ``clean_byte) s root)
    learn (return mkApp2 (mkConst ``clean_number) s root)
    for part in all do
      if part.hasLooseBVars then continue
      if part.isAppOfArity `Vergo.indexText 2 then
        let #[xs, ys] := part.getAppArgs | continue
        for n in absent do
          try learn do
            let known := mkApp2 (mkConst n) s root
            unless ← withTransparency .instances <| isDefEq (← inferType known) (mkNot (← mkAppM ``List.IsInfix #[ys, xs])) do throwError "another text"
            mkAppM ``missing #[mkApp2 (mkConst `Vergo.indexText_spec) xs ys, known]
          catch _ => pure ()
        continue
      unless part.isAppOfArity ``List.IsInfix 3 do continue
      for n in absent do
        try learn do
          let known := mkApp2 (mkConst n) s root
          unless ← withTransparency .instances <| isDefEq (← inferType known) (mkNot part) do throwError "another text"
          mkExpectedTypeHint known (mkNot part)
        catch _ => pure ()
  unless found do throwError "no result"

/-- Every string is short enough. -/
macro "path_fits" : tactic => `(tactic| (unfold Fits; (try simp only [List.length_append, List.length_cons, List.length_nil] at *); omega))

/-- Prove a goal about how a result starts, or what it does not contain. -/
macro "path_known" : tactic => `(tactic| (
  path_facts
  first
  | contradiction
  | omega
  | (simp_all; done)
  | (rename_i known
     obtain ⟨t, h⟩ := known
     simp only [h] at *
     simp; done)))

macro "path_rule" : tactic => `(tactic| first
  | path_known
  | (simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Int.toNat_zero, Int.toNat_natCast, List.drop_zero,
       List.length_cons, List.length_nil, Nat.zero_add, ge_iff_le] at *
     path_known))

/-! ### Finding the function in a model -/

theorem plus {n k : Nat} (big : n ≤ 9223372036854775807) (r : Nat) (h : r + k ≤ n) : (BitVec.ofInt 64 ((k : Int) + r)).toInt = ((r + k : Nat) : Int) := by
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]; omega

theorem plus1 {n : Nat} (big : n ≤ 9223372036854775807) (r : Nat) (h : r + 1 ≤ n) : (BitVec.ofInt 64 (1 + (r : Int))).toInt = ((r + 1 : Nat) : Int) := plus big r (k := 1) h
theorem plus2 {n : Nat} (big : n ≤ 9223372036854775807) (r : Nat) (h : r + 2 ≤ n) : (BitVec.ofInt 64 (2 + (r : Int))).toInt = ((r + 2 : Nat) : Int) := plus big r (k := 2) h
theorem at_pos {s : Text} {i : Nat} {c : BitVec 8} (h : s[i]? = some c) :
    (0 ≤ (i : Int) ∧ (i : Int) < (s.length : Int)) ∧ (i : Int) < (s.length : Int) ∧ ¬ (i : Int) = (s.length : Int) ∧ i + 1 ≤ s.length ∧ (s[i]?).getD 0 = c := by
  have := (List.getElem?_eq_some_iff.mp h).1
  exact ⟨by omega, by omega, by omega, by omega, by rw [h]; rfl⟩
theorem at_end {s : Text} {i : Nat} (h : s[i]? = none) (big : i ≤ s.length) : (i : Int) = (s.length : Int) ∧ ¬ (i : Int) < (s.length : Int) := by
  have := List.getElem?_eq_none_iff.mp h
  omega
theorem slash_or {s : Text} {i : Nat} (h : s[i]? ≠ none ∧ s[i]? ≠ some 47#8) : ∃ c, s[i]? = some c ∧ c ≠ 47#8 := by
  cases e : s[i]? with
  | none => exact absurd e h.1
  | some c => exact ⟨c, rfl, fun x => h.2 (by rw [e, x])⟩
theorem less (w : Nat) (h : w + 1 ≤ 9223372036854775807) : (BitVec.ofInt 64 (((w + 1 : Nat) : Int) - 1)).toInt = (w : Int) := by
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]; omega
theorem slash_literal : (47 : BitVec 8) = 47#8 := rfl
theorem dot_literal : (46 : BitVec 8) = 46#8 := rfl
theorem is_slash (c : BitVec 8) : decide (47#8 = c) = decide (c = 47#8) := by simp [eq_comm]


/-- One step of a loop in a model, with what decides its branches. -/
syntax "moves" "[" term,* "]" : tactic
macro_rules
  | `(tactic| moves [$ts,*]) => `(tactic| simp (config := { decide := true }) only [Int.toNat_natCast, reduceIte, ite_true, ite_false, ne_eq, not_true_eq_false,
      not_false_eq_true, slash_literal, dot_literal, is_slash, decide_eq_true_eq, Bool.false_eq_true, Int.natCast_zero, gt_iff_lt, and_self, $[$ts:term],*])

open Command in
/-- Show that the function `n` in a model is path.Clean, or the one of path/filepath
if `file` is set, whose buffer has two more fields and whose loop keeps the path. -/
def linkClean (n : Ident) (file : Bool) : CommandElabM Unit := do
  let #[impl, entry, run, step, done, written, lemma1, lemma2, linked] := idents n.getId
    #["implementation", "entry", "run", "step", "Step.done", "written", "path_write", "path_writes", "path_moves"] | return
  let part (i : Nat) := mkIdent (`_root_ ++ n.getId ++ .mkSimple s!"Callee{i}" ++ `implementation)
  let #[bind, made, make] := #[`Vergo.Outcome.bindOr, `Vergo.Outcome.done, `GoRecords.lazybuf.mk].map mkIdent | return
  let (add, text, index) := if file then (part 3, part 5, part 6) else (part 0, part 1, part 2)
  let mk ← if file then `((fun (p b : Text) (w : Int) => $make p b w p 0)) else `((fun (p b : Text) (w : Int) => $make p b w))
  let loop ← if file then `((fun f a b r d rt n st => $run s f a b r d s rt n st)) else `($run s)
  let mut defs : Array Term := #[run, step, bind]
  if file then defs := defs ++ #[(part 0 : Term), part 1, part 2, part 4]
  linkFunction #[← `(command|
    theorem $lemma1 (p b : Text) (w : Nat) (c : BitVec 8) (big : p.length ≤ 9223372036854775807) (h1 : w < p.length) (h2 : w ≤ b.length) :
        $add ($mk p b w) c = $made ($mk p (b.take w ++ [c]) (w + 1 : Nat)) := by
      have := plus1 big w (by omega)
      simp only [$add:ident]
      rw [if_pos (by omega), if_pos (by omega)]
      simp only [Int.toNat_natCast, Int.toNat_zero, List.drop_zero]
      exact congrArg (fun n => $made ($mk p _ n)) this), ← `(command|
    theorem $lemma2 (p b : Text) (w : Nat) (c : BitVec 8) (big : p.length ≤ 9223372036854775807) (h1 : w < p.length) (h2 : w = b.length) :
        $add ($mk p b w) c = $made ($mk p (b ++ [c]) (w + 1 : Nat)) := by
      rw [$lemma1:ident p b w c big h1 (by omega), List.take_of_length_le (by omega)]), ← `(command|
    theorem $linked (s : Text) (rt : Bool) (big : s.length ≤ 9223372036854775807) (full : 0 < s.length) : Moves s rt $loop ($mk s) $done where
      skip f r d w b h := by
        obtain ⟨a1, a2, a3, a4, a5⟩ := at_pos h
        have p1 := plus1 big r a4
        moves [$defs,*, a1, a2, a5, p1]
      dot f r d w b h h' := by
        obtain ⟨a1, a2, a3, a4, a5⟩ := at_pos h
        have p1 := plus1 big r a4
        rcases h' with h' | h'
        · obtain ⟨b1, b2⟩ := at_end h' a4
          moves [$defs,*, a1, a2, a5, p1, b1]
        · obtain ⟨b1, b2, b3, b4, b5⟩ := at_pos h'
          moves [$defs,*, a1, a2, a5, p1, b1, b2, b3, b5]
      up f r d w b h h1 h2 lt big' := by
        obtain ⟨a1, a2, a3, a4, a5⟩ := at_pos h
        have p1 := plus1 big r a4
        obtain ⟨b1, b2, b3, b4, b5⟩ := at_pos h1
        have p2 := plus2 big r b4
        have lt : (d : Int) < ((w + 1 : Nat) : Int) := by omega
        have l := less w (by omega)
        rcases h2 with h' | h'
        · obtain ⟨c1, c2⟩ := at_end h' b4
          moves [$defs,*, a1, a2, a5, p1, b1, b2, b3, b5, p2, c1, lt, l]
        · obtain ⟨c1, c2, c3, c4, c5⟩ := at_pos h'
          moves [$defs,*, a1, a2, a5, p1, b1, b2, b3, b5, p2, c1, c2, c3, c5, lt, l]
      stay f r d w b h h1 h2 le hr := by
        obtain ⟨a1, a2, a3, a4, a5⟩ := at_pos h
        have p1 := plus1 big r a4
        obtain ⟨b1, b2, b3, b4, b5⟩ := at_pos h1
        have p2 := plus2 big r b4
        have lt : ¬ (d : Int) < (w : Int) := by omega
        rcases h2 with h' | h'
        · obtain ⟨c1, c2⟩ := at_end h' b4
          moves [$defs,*, a1, a2, a5, p1, b1, b2, b3, b5, p2, c1, lt, hr]
        · obtain ⟨c1, c2, c3, c4, c5⟩ := at_pos h'
          moves [$defs,*, a1, a2, a5, p1, b1, b2, b3, b5, p2, c1, c2, c3, c5, lt, hr]
      first f r d b h h1 h2 hr := by
        obtain ⟨a1, a2, a3, a4, a5⟩ := at_pos h
        have p1 := plus1 big r a4
        obtain ⟨b1, b2, b3, b4, b5⟩ := at_pos h1
        have p2 := plus2 big r b4
        have lt : ¬ (d : Int) < ((0 : Nat) : Int) := by omega
        have w1 : $add ($mk s b 0) 46#8 = $made ($mk s [46#8] 1) := $lemma1 s b 0 46#8 big (by omega) (by omega)
        have w2 : $add ($mk s [46#8] 1) 46#8 = $made ($mk s [46#8, 46#8] 2) := $lemma1 s [46#8] 1 46#8 big (by omega) (by simp)
        have lt : ¬ (d : Int) < 0 := by omega
        rcases h2 with h' | h'
        · obtain ⟨c1, c2⟩ := at_end h' b4
          moves [$defs,*, a1, a2, a5, p1, b1, b2, b3, b5, p2, c1, lt, hr, w1, w2, List.take_zero, List.nil_append]
          rfl
        · obtain ⟨c1, c2, c3, c4, c5⟩ := at_pos h'
          moves [$defs,*, a1, a2, a5, p1, b1, b2, b3, b5, p2, c1, c2, c3, c5, lt, hr, w1, w2, List.take_zero, List.nil_append]
          rfl
      parent f r d w b h h1 h2 le hr pos hw room := by
        obtain ⟨a1, a2, a3, a4, a5⟩ := at_pos h
        have p1 := plus1 big r a4
        obtain ⟨b1, b2, b3, b4, b5⟩ := at_pos h1
        have p2 := plus2 big r b4
        have lt : ¬ (d : Int) < (w : Int) := by omega
        have pos : (0 : Int) < (w : Int) := by omega
        have w1 := $lemma1 s b w 47#8 big (by omega) hw
        have w2 := $lemma2 s (b.take w ++ [47#8]) (w + 1) 46#8 big (by omega) (by rw [List.length_append, List.length_take, List.length_singleton]; omega)
        have w3 := $lemma2 s (b.take w ++ [47#8] ++ [46#8]) (w + 2) 46#8 big (by omega) (by rw [List.length_append, List.length_append, List.length_take, List.length_singleton, List.length_singleton]; omega)
        rcases h2 with h' | h'
        · obtain ⟨c1, c2⟩ := at_end h' b4
          moves [$defs,*, a1, a2, a5, p1, b1, b2, b3, b5, p2, c1, lt, hr, pos, w1, w2, w3]
          simp [Int.add_assoc]
        · obtain ⟨c1, c2, c3, c4, c5⟩ := at_pos h'
          moves [$defs,*, a1, a2, a5, p1, b1, b2, b3, b5, p2, c1, c2, c3, c5, lt, hr, pos, w1, w2, w3]
          simp [Int.add_assoc]
      start f r d w b c h ne dots hw := by
        obtain ⟨a1, a2, a3, a4, a5⟩ := at_pos h
        have p1 := plus1 big r a4
        have w0 : rt = true → (w : Int) = 1 := by intro e; subst e; exact congrArg Nat.cast hw
        have w1 : rt = false → (w : Int) = 0 := by intro e; subst e; exact congrArg Nat.cast hw
        by_cases h46 : c = 46#8
        · subst h46
          obtain ⟨n1, n2, n3⟩ := dots rfl
          obtain ⟨x, hx, x47⟩ := slash_or ⟨n1, n2⟩
          obtain ⟨b1, b2, b3, b4, b5⟩ := at_pos hx
          have p2 := plus2 big r b4
          by_cases x46 : x = 46#8
          · subst x46
            obtain ⟨y, hy, y47⟩ := slash_or (n3 hx)
            obtain ⟨c1, c2, c3, c4, c5⟩ := at_pos hy
            cases rt
            · moves [$defs,*, a1, a2, a5, p1, b1, b2, b3, b5, p2, c1, c2, c3, c5, y47, w1 rfl]
            · moves [$defs,*, a1, a2, a5, p1, b1, b2, b3, b5, p2, c1, c2, c3, c5, y47, w0 rfl]
          · cases rt
            · moves [$defs,*, a1, a2, a5, p1, b1, b2, b3, b5, x47, x46, w1 rfl]
            · moves [$defs,*, a1, a2, a5, p1, b1, b2, b3, b5, x47, x46, w0 rfl]
        · cases rt
          · moves [$defs,*, a1, a2, a5, ne, h46, w1 rfl]
          · moves [$defs,*, a1, a2, a5, ne, h46, w0 rfl]
      split f r d w b c h ne dots hw hb room := by
        obtain ⟨a1, a2, a3, a4, a5⟩ := at_pos h
        have p1 := plus1 big r a4
        have w0 : rt = true → ¬ (w : Int) = 1 := by intro e h; subst e; exact hw (Int.ofNat.inj h)
        have w1 : rt = false → ¬ (w : Int) = 0 := by intro e h; subst e; exact hw (Int.ofNat.inj h)
        have w2 := $lemma1 s b w 47#8 big room hb
        by_cases h46 : c = 46#8
        · subst h46
          obtain ⟨n1, n2, n3⟩ := dots rfl
          obtain ⟨x, hx, x47⟩ := slash_or ⟨n1, n2⟩
          obtain ⟨b1, b2, b3, b4, b5⟩ := at_pos hx
          have p2 := plus2 big r b4
          by_cases x46 : x = 46#8
          · subst x46
            obtain ⟨y, hy, y47⟩ := slash_or (n3 hx)
            obtain ⟨c1, c2, c3, c4, c5⟩ := at_pos hy
            cases rt
            · moves [$defs,*, a1, a2, a5, p1, b1, b2, b3, b5, p2, c1, c2, c3, c5, y47, w1 rfl, w2]
            · moves [$defs,*, a1, a2, a5, p1, b1, b2, b3, b5, p2, c1, c2, c3, c5, y47, w0 rfl, w2]
          · cases rt
            · moves [$defs,*, a1, a2, a5, p1, b1, b2, b3, b5, x47, x46, w1 rfl, w2]
            · moves [$defs,*, a1, a2, a5, p1, b1, b2, b3, b5, x47, x46, w0 rfl, w2]
        · cases rt
          · moves [$defs,*, a1, a2, a5, ne, h46, w1 rfl, w2]
          · moves [$defs,*, a1, a2, a5, ne, h46, w0 rfl, w2]
      copy f r d w b c h ne hw room := by
        obtain ⟨a1, a2, a3, a4, a5⟩ := at_pos h
        have p1 := plus1 big r a4
        have w1 := $lemma1 s b w c big room hw
        moves [$defs,*, a1, a2, a5, p1, ne, w1]
      copied f r d w b h big' := by
        rcases h with h' | h'
        · obtain ⟨b1, b2⟩ := at_end h' big'
          moves [$defs,*, b2]
        · obtain ⟨b1, b2, b3, b4, b5⟩ := at_pos h'
          moves [$defs,*, b1, b2, b5]
      back f r d w b c lt h ne big' := by
        obtain ⟨a1, a2, a3, a4, a5⟩ := at_pos h
        have lt : (d : Int) < ((w + 1 : Nat) : Int) := by omega
        have l := less w (by omega)
        moves [$defs,*, $index:ident, a1, a5, lt, l, ne]
      stop f r d w b h := by
        by_cases lt : d < w
        · have h := h.resolve_left (by omega)
          obtain ⟨a1, a2, a3, a4, a5⟩ := at_pos h
          have lt : (d : Int) < (w : Int) := by omega
          moves [$defs,*, $index:ident, a1, a5, lt]
        · have lt : ¬ (d : Int) < (w : Int) := by omega
          moves [$defs,*, lt]
      ends f d w b hw := by
        have a : ¬ (s.length : Int) < (s.length : Int) := by omega
        have len : 0 ≤ (0 : Int) ∧ 0 ≤ (w : Int) ∧ (w : Int) ≤ (b.length : Int) := by omega
        have len' : 0 ≤ (w : Int) ∧ (w : Int) ≤ (b.length : Int) := by omega
        by_cases z : w = 0
        · subst z
          have w1 : $add ($mk s b 0) 46#8 = $made ($mk s [46#8] 1) := $lemma1 s b 0 46#8 big full (Nat.zero_le _)
          have t1 : $text ($mk s [46#8] 1) = $made [46#8] := rfl
          moves [$defs,*, a, orDot, List.take_zero, w1, t1]
        · have z' : ¬ (w : Int) = 0 := by omega
          have some : b.take w ≠ [] := by intro h; have := congrArg List.length h; rw [List.length_take, List.length_nil] at this; omega
          moves [$defs,*, $text:ident, a, z', len, len', orDot, some, List.drop_zero, Int.toNat_zero]), ← `(command|
    theorem $written (s : Text) (h : Fits s) (f : Nat) (hf : 6 * s.length + 2 ≤ f) : $impl s f = $done (clean s) := by
      by_cases none : s = []
      · subst none; rfl
      have pos := List.length_pos_iff.mpr none
      have big : s.length ≤ 9223372036854775807 := by unfold Fits at h; omega
      obtain ⟨c, hc⟩ : ∃ c, s[0]? = some c := ⟨s[0], List.getElem?_eq_getElem pos⟩
      obtain ⟨a1, a2, a3, a4, a5⟩ := at_pos hc
      have first : $add ($mk s [] 0) 47#8 = $made ($mk s [47#8] 1) := $lemma1 s [] 0 47#8 big pos (Nat.le_refl _)
      have cut : (s.take s.length).drop 0 = s := by simp
      have test : (s[0]? == some 47#8) = decide (c = 47#8) := by rw [hc]; rfl
      have a6 : (0 : Int) < (s.length : Int) := a2
      refine cleans s none $loop ($mk s) $done ($linked s _ big pos) ($impl s) ?_ ?_ f hf
      · intro h f
        rw [hc] at h
        have h : c = 47#8 := Option.some.inj h
        moves [$defs,*, $impl:ident, $entry:ident, none, cut, a1, a5, h, test, first, Int.natCast_one, Int.toNat_zero, Int.le_refl, Int.reduceLT, Int.reduceLE, Int.natCast_nonneg, true_and, a6]
      · intro h f
        have h : ¬ c = 47#8 := fun e => h (by rw [hc, e])
        moves [$defs,*, $impl:ident, $entry:ident, none, cut, a1, a5, h, test, first, Int.toNat_zero, Int.le_refl, Int.reduceLT, Int.reduceLE, Int.natCast_nonneg, true_and, a6])]

@[inherit_doc linkClean] elab "link_clean " n:ident : command => do
  linkClean n false
  linkClean n true

end RulePath
