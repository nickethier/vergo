import RuleArithmetic
import Lean.Elab.Tactic.Omega

namespace RuleLists
open Lean Meta Elab Tactic

def Ends {α : Type} (run : Nat → α) (x : α) : Prop := ∃ n, ∀ f, n ≤ f → run f = x

theorem Ends.const {α : Type} {x y : α} (h : x = y) : Ends (fun _ => x) y := ⟨0, fun _ _ => h⟩
theorem Ends.fuel {α : Type} {run : Nat → α} {x : α} (h : Ends (fun f => run f) x) : ∃ f, run f = x := h.elim fun n h => ⟨n, h n (Nat.le_refl n)⟩

/-- The element with a number, as models read it. -/
def el {α : Type} (xs : List α) (z : α) (i : Nat) : α := (xs[i]?).getD z

section
variable {S α : Type} {v : α} (C : S → Nat → α)

/-- `y` is what the loop returns after at most `n` passes, for every budget. -/
theorem Ends.after (go : Nat → Nat → S) {y : Nat → S} (n : Nat) (same : ∀ b f, n ≤ f → go b f = y b)
    (h : Ends (fun f => C (y f) f) v) : Ends (fun f => C (go f f) f) v := by
  obtain ⟨m, h⟩ := h
  exact ⟨max n m, fun f hf => by have := h f (by omega); simp only [← same f f (by omega : n ≤ f)] at this; exact this⟩

theorem first_place (q : Nat → Prop) (n : Nat) : (∃ i, i < n ∧ q i ∧ ∀ k, k < i → ¬ q k) ∨ ∀ k, k < n → ¬ q k := by
  induction n with
  | zero => exact .inr fun k h => absurd h (Nat.not_lt_zero k)
  | succ n ih =>
    rcases ih with ⟨i, a, b⟩ | h
    · exact .inl ⟨i, by omega, b⟩
    · by_cases q n
      · exact .inl ⟨n, by omega, ‹q n›, h⟩
      · refine .inr fun k hk => ?_
        by_cases e : k = n
        · exact e ▸ ‹¬ q n›
        · exact h k (by omega)

/-- A loop that goes up and stops at the first place with `q`. -/
theorem up (go : Nat → Nat → Int → S) (n : Nat) (place : Nat → Int) (q : Nat → Prop) (stop : Nat → Nat → S) (last : Nat → S)
    (pass : ∀ b f i, i < n → (q i → go b (f + 1) (place i) = stop b i) ∧ (¬ q i → go b (f + 1) (place i) = go b f (place (i + 1))))
    (done : ∀ b f, go b (f + 1) (place n) = last b)
    (found : ∀ i, i < n → q i → (∀ k, k < i → ¬ q k) → Ends (fun f => C (stop f i) f) v)
    (none : (∀ k, k < n → ¬ q k) → Ends (fun f => C (last f) f) v) : Ends (fun f => C (go f f (place 0)) f) v := by
  have goes : ∀ b f i, i ≤ n → (∀ k, k < i → ¬ q k) → go b (f + i) (place 0) = go b f (place i) := by
    intro b f i hi h
    induction i generalizing f with
    | zero => rfl
    | succ i ih => rw [show f + (i + 1) = f + 1 + i by omega, ih (f + 1) (by omega) fun k hk => h k (by omega), (pass b f i (by omega)).2 (h i (by omega))]
  rcases first_place q n with ⟨i, a, b, c⟩ | h
  · refine Ends.after C (fun b f => go b f (place 0)) (i + 1) (fun b' f hf => ?_) (found i a b c)
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 + i := ⟨f - 1 - i, by omega⟩
    simp only []; rw [goes _ _ i (by omega) c, (pass _ _ i a).1 b]
  · refine Ends.after C (fun b f => go b f (place 0)) (n + 1) (fun b' f hf => ?_) (none h)
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 + n := ⟨f - 1 - n, by omega⟩
    simp only []; rw [goes _ _ n (by omega) h, done]

/-- A loop that goes down to `lo` and stops at the first place with `q`. -/
theorem down (go : Nat → Nat → Int → S) (n lo : Nat) (q : Nat → Prop) (stop : Nat → Nat → S) (last : Nat → S)
    (pass : ∀ b f i, lo ≤ i → i < n → (q i → go b (f + 1) i = stop b i) ∧ (¬ q i → go b (f + 1) i = go b f ((i : Int) - 1)))
    (done : ∀ b f (i : Int), -1 ≤ i → i < lo → go b (f + 1) i = last b)
    (found : ∀ i, lo ≤ i → i < n → q i → (∀ k, i < k → k < n → ¬ q k) → Ends (fun f => C (stop f i) f) v)
    (none : (∀ k, lo ≤ k → k < n → ¬ q k) → Ends (fun f => C (last f) f) v) : Ends (fun f => C (go f f ((n : Int) - 1)) f) v := by
  by_cases some : lo < n
  · let place (i : Nat) : Int := (n : Int) - 1 - i
    have := up (v := v) C go (n - lo) place (fun i => q (n - 1 - i)) (fun b i => stop b (n - 1 - i)) last ?_ ?_ ?_ ?_
    · simpa [place] using this
    · intro b f i hi
      have p := pass b f (n - 1 - i) (by omega) (by omega)
      have e : ((n - 1 - i : Nat) : Int) = place i := by simp only [place]; omega
      have e' : place i - 1 = place (i + 1) := by simp only [place]; omega
      rwa [e, e'] at p
    · intro b f; exact done b f _ (by simp only [place]; omega) (by simp only [place]; omega)
    · intro i hi qi h
      refine found _ (by omega) (by omega) qi fun k a b => ?_
      have := h (n - 1 - k) (by omega)
      simp only [] at this; rwa [show n - 1 - (n - 1 - k) = k by omega] at this
    · intro h
      refine none fun k a b => ?_
      have := h (n - 1 - k) (by omega)
      simp only [] at this; rwa [show n - 1 - (n - 1 - k) = k by omega] at this
  · refine Ends.after C (fun b f => go b f ((n : Int) - 1)) 1 (fun b f hf => ?_) (none fun k a b => by omega)
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    exact done b g _ (by omega) (by omega)

/-- A binary search. Whatever `less` is, it ends at a place between one with `less` and one without. -/
theorem halves (go : Nat → Nat → Int → Int → S) (n : Nat) (less : Nat → Prop) (last : Nat → Nat → S)
    (pass : ∀ b f i j, i < j → j ≤ n → (less ((i + j) / 2) → go b (f + 1) i j = go b f (((i + j) / 2 : Nat) + 1) j) ∧
      (¬ less ((i + j) / 2) → go b (f + 1) i j = go b f i ((i + j) / 2 : Nat)))
    (done : ∀ b f i, i ≤ n → go b (f + 1) i i = last b i)
    (found : ∀ i, i ≤ n → (0 < i → less (i - 1)) → (i < n → ¬ less i) → Ends (fun f => C (last f i) f) v) :
    Ends (fun f => C (go f f 0 n) f) v := by
  have goes : ∀ d i j, j - i ≤ d → i ≤ j → j ≤ n → (0 < i → less (i - 1)) → (j < n → ¬ less j) →
      ∃ k, k ≤ n ∧ (0 < k → less (k - 1)) ∧ (k < n → ¬ less k) ∧ ∀ b f, d + 1 ≤ f → go b f i j = last b k := by
    intro d
    induction d with
    | zero =>
      intro i j a b c lo hi
      obtain rfl : i = j := by omega
      refine ⟨i, c, lo, hi, fun b f hf => ?_⟩
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      exact done b g i c
    | succ d ih =>
      intro i j a b c lo hi
      by_cases e : i = j
      · subst e
        refine ⟨i, c, lo, hi, fun b f hf => ?_⟩
        obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
        exact done b g i c
      · by_cases l : less ((i + j) / 2)
        · obtain ⟨k, x, y, z, w⟩ := ih ((i + j) / 2 + 1) j (by omega) (by omega) c (fun _ => l) hi
          refine ⟨k, x, y, z, fun b f hf => ?_⟩
          obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
          rw [(pass b g i j (by omega) c).1 l]; exact w b g (by omega)
        · obtain ⟨k, x, y, z, w⟩ := ih i ((i + j) / 2) (by omega) (by omega) (by omega) lo (fun _ => l)
          refine ⟨k, x, y, z, fun b f hf => ?_⟩
          obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
          rw [(pass b g i j (by omega) c).2 l]; exact w b g (by omega)
  obtain ⟨k, x, y, z, w⟩ := goes n 0 n (by omega) (by omega) (by omega) (by omega) (by omega)
  exact Ends.after C (fun b f => go b f 0 n) (n + 1) (fun b f hf => w b f hf) (found k x y z)
end

/-- What a loop has collected before pass `n`, if it appends `val i` for each `i` with `keep`: element `k` of the
list is from pass `at_ k`, and pass `i` made element `to i`. -/
structure Kept {β : Type} (keep : Nat → Prop) (val : Nat → β) (n : Nat) (l : List β) (at_ to : Nat → Nat) : Prop where
  from_ : ∀ k, k < l.length → at_ k < n ∧ keep (at_ k)
  same : ∀ z k, k < l.length → el l z k = val (at_ k)
  order : ∀ a b, a < b → b < l.length → at_ a < at_ b
  all : ∀ i, i < n → keep i → to i < l.length ∧ at_ (to i) = i
  there : ∀ z i, i < n → keep i → el l z (to i) = val i
  most : l.length ≤ n

theorem el_append {β : Type} (l : List β) (x z : β) (k : Nat) : el (l ++ [x]) z k = if k = l.length then x else el l z k := by
  simp only [el]
  split
  · subst k; simp
  · by_cases h : k < l.length
    · rw [List.getElem?_append_left h]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem Kept.skip {β : Type} {keep : Nat → Prop} {val : Nat → β} {n : Nat} {l : List β} {p w : Nat → Nat} (h : Kept keep val n l p w)
    (no : ¬ keep n) : Kept keep val (n + 1) l p w where
  from_ k hk := by have := h.from_ k hk; exact ⟨by omega, this.2⟩
  same := h.same
  order := h.order
  all i hi ki := h.all i (by have : i ≠ n := fun e => no (e ▸ ki); omega) ki
  there z i hi ki := h.there z i (by have : i ≠ n := fun e => no (e ▸ ki); omega) ki
  most := by have := h.most; omega

theorem Kept.add {β : Type} {keep : Nat → Prop} {val : Nat → β} {n : Nat} {l : List β} {p w : Nat → Nat} (h : Kept keep val n l p w)
    (yes : keep n) : Kept keep val (n + 1) (l ++ [val n]) (fun k => if k = l.length then n else p k) (fun i => if i = n then l.length else w i) where
  from_ k hk := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hk
    by_cases e : k = l.length
    · simp [e, yes]
    · have := h.from_ k (by omega)
      simp only [e, if_false]; exact ⟨by omega, this.2⟩
  same z k hk := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hk
    rw [el_append]
    by_cases e : k = l.length
    · simp [e]
    · simp only [e, if_false]; exact h.same z k (by omega)
  order a b lt hb := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hb
    have : a ≠ l.length := by omega
    simp only [this, if_false]
    split
    · exact (h.from_ a (by omega)).1
    · exact h.order a b lt (by omega)
  all i hi ki := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    by_cases e : i = n
    · simp [e]
    · have := h.all i (by omega) ki
      simp only [e, if_false]
      refine ⟨by omega, ?_⟩
      rw [if_neg (by omega)]; exact this.2
  there z i hi ki := by
    rw [el_append]
    by_cases e : i = n
    · simp [e]
    · have := h.all i (by omega) ki
      simp only [e, if_false]; rw [if_neg (by omega)]; exact h.there z i (by omega) ki
  most := by have := h.most; simp; omega

/-- A loop that goes up and appends `val i` to a list for each `i` with `keep`. -/
theorem collect {S α β : Type} {v : α} (C : S → Nat → α) (go : Nat → Nat → List β → Int → S) (n : Nat) (place : Nat → Int)
    (q keep : Nat → Prop) (val : Nat → β) (stop : Nat → List β → Nat → S) (last : Nat → List β → S)
    (pass : ∀ b f l i, i < n → (q i → go b (f + 1) l (place i) = stop b l i) ∧
      (¬ q i → keep i → go b (f + 1) l (place i) = go b f (l ++ [val i]) (place (i + 1))) ∧
      (¬ q i → ¬ keep i → go b (f + 1) l (place i) = go b f l (place (i + 1))))
    (done : ∀ b f l, go b (f + 1) l (place n) = last b l)
    (found : ∀ i, i < n → q i → (∀ k, k < i → ¬ q k) → ∀ l p w, Kept keep val i l p w → Ends (fun f => C (stop f l i) f) v)
    (none : (∀ k, k < n → ¬ q k) → ∀ l p w, Kept keep val n l p w → Ends (fun f => C (last f l) f) v) :
    Ends (fun f => C (go f f [] (place 0)) f) v := by
  have goes : ∀ i, i ≤ n → (∀ k, k < i → ¬ q k) → ∃ l p w, Kept keep val i l p w ∧
      ∀ b f, go b (f + i) [] (place 0) = go b f l (place i) := by
    intro i hi h
    induction i with
    | zero => exact ⟨[], id, id, ⟨by simp, by simp, by simp, by omega, by omega, by simp⟩, fun _ _ => rfl⟩
    | succ i ih =>
      obtain ⟨l, p, w, a, b⟩ := ih (by omega) fun k hk => h k (by omega)
      by_cases k : keep i
      · refine ⟨_, _, _, a.add k, fun b' f => ?_⟩
        rw [show f + (i + 1) = f + 1 + i by omega, b, (pass _ _ _ i (by omega)).2.1 (h i (by omega)) k]
      · refine ⟨_, _, _, a.skip k, fun b' f => ?_⟩
        rw [show f + (i + 1) = f + 1 + i by omega, b, (pass _ _ _ i (by omega)).2.2 (h i (by omega)) k]
  rcases first_place q n with ⟨i, a, b, c⟩ | h
  · obtain ⟨l, p, w, x, y⟩ := goes i (by omega) c
    refine Ends.after C (fun b f => go b f [] (place 0)) (y := fun b => stop b l i) (i + 1) (fun b' f hf => ?_) (found i a b c l p w x)
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 + i := ⟨f - 1 - i, by omega⟩
    simp only []; rw [y, (pass _ _ _ i a).1 b]
  · obtain ⟨l, p, w, x, y⟩ := goes n (by omega) h
    refine Ends.after C (fun b f => go b f [] (place 0)) (y := fun b => last b l) (n + 1) (fun b' f hf => ?_) (none h l p w x)
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 + n := ⟨f - 1 - n, by omega⟩
    simp only []; rw [y, done]

/-- Numbers that never get smaller from one place to the next. -/
theorem steady (r : Nat → Int) (n : Nat) (h : ∀ i, i + 1 < n → r i ≤ r (i + 1)) : ∀ i j, i ≤ j → j < n → r i ≤ r j := by
  intro i j a b
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
  clear a
  induction d with
  | zero => exact Int.le_refl _
  | succ d ih => exact Int.le_trans (ih (by omega)) (h (i + d) b)

/-- If the order of the elements of a list is consistent, each of them can be given a number so that the
numbers have the same order. -/
theorem ranks {α : Type} (L : List α) (cmp : α → α → Int) (anti : ∀ a b, (cmp a b < 0 ↔ 0 < cmp b a))
    (trans : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, cmp a b ≤ 0 → cmp b c ≤ 0 → cmp a c ≤ 0) :
    ∃ rank : α → Int, ∀ a ∈ L, ∀ b ∈ L, (cmp a b < 0 ↔ rank a < rank b) ∧ (cmp a b = 0 ↔ rank a = rank b) := by
  let rank (a : α) : Nat := L.countP fun b => decide (cmp b a < 0)
  have mono : ∀ a ∈ L, ∀ b ∈ L, cmp a b ≤ 0 → rank a ≤ rank b := by
    intro a ha b hb h
    refine List.countP_mono_left fun x hx => ?_
    simp only [decide_eq_true_eq]
    intro lt
    have le := trans x hx a ha b hb (by omega) h
    by_cases e : cmp x b = 0
    · have := anti x b; have := anti b x
      have back := trans b hb x hx a ha (by omega) (by omega)
      have back := trans b hb a ha x hx
      have := anti a b; have := anti b a; have := anti a x; have := anti x a
      have := trans a ha b hb x hx h (by omega)
      omega
    · omega
  have strict : ∀ a ∈ L, ∀ b ∈ L, cmp a b < 0 → rank a < rank b := by
    intro a ha b hb h
    have : ∀ M : List α, a ∈ M → (∀ x ∈ M, x ∈ L) → M.countP (fun x => decide (cmp x a < 0)) < M.countP (fun x => decide (cmp x b < 0)) := by
      intro M
      induction M with
      | nil => simp
      | cons x M ih =>
        intro mem sub
        have sub' : ∀ y ∈ M, y ∈ L := fun y hy => sub y (List.mem_cons_of_mem _ hy)
        have le : M.countP (fun x => decide (cmp x a < 0)) ≤ M.countP (fun x => decide (cmp x b < 0)) := by
          refine List.countP_mono_left fun y hy => ?_
          simp only [decide_eq_true_eq]
          intro lt
          have := trans y (sub' y hy) a ha b hb (by omega) (by omega)
          by_cases e : cmp y b = 0
          · have := anti y b; have := anti b y; have := anti a y; have := anti y a
            have := trans a ha b hb y (sub' y hy) (by omega) (by omega)
            omega
          · omega
        have self : cmp a a = 0 := by have := anti a a; omega
        rw [List.countP_cons, List.countP_cons]
        by_cases e : a ∈ M
        · have := ih e sub'
          have one : (if decide (cmp x a < 0) = true then 1 else 0) ≤ (if decide (cmp x b < 0) = true then 1 else 0) := by
            simp only [decide_eq_true_eq]
            by_cases lt : cmp x a < 0
            · have xL := sub x List.mem_cons_self
              have := trans x xL a ha b hb (by omega) (by omega)
              have : cmp x b < 0 := by
                by_cases e : cmp x b = 0
                · have := anti x b; have := anti b x; have := anti a x; have := anti x a
                  have := trans a ha b hb x xL (by omega) (by omega)
                  omega
                · omega
              simp [lt, this]
            · simp [lt]
          omega
        · obtain rfl : a = x := by rcases List.mem_cons.mp mem with h | h; exact h; exact absurd h e
          simp only [self, decide_eq_true_eq, h, if_true, Int.lt_irrefl, if_false]; omega
    exact this L ha fun _ h => h
  refine ⟨fun a => (rank a : Int), fun a ha b hb => ?_⟩
  have := anti a b; have := anti b a
  have p := strict a ha b hb; have q := strict b hb a ha
  have r := mono a ha b hb; have s := mono b hb a ha
  constructor <;> constructor <;> (intro h; simp only at h ⊢; omega)

theorem wrap (x : Int) (h : -9223372036854775808 ≤ x ∧ x < 9223372036854775808) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
/-- The middle that a binary search calculates as `int(uint(i+j) >> 1)`. -/
theorem middle (x : Int) (i j : Nat) (e : x = i + j) (h : i < 9223372036854775808 ∧ j < 9223372036854775808) :
    (BitVec.ofNat 64 ((BitVec.ofInt 64 (BitVec.ofInt 64 x).toInt : BitVec 64) >>> (1 : Nat)).toNat).toInt = ((i + j) / 2 : Nat) := by
  subst e
  have a : (BitVec.ofInt 64 (BitVec.ofInt 64 ((i : Int) + j)).toInt).toNat = i + j := by
    rw [BitVec.ofInt_toInt, show (i : Int) + j = ((i + j : Nat) : Int) by omega, BitVec.ofInt_natCast, BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_ushiftRight, a, Nat.shiftRight_eq_div_pow, ← BitVec.ofInt_natCast, wrap _ (by omega)]

theorem middle' (i j : Nat) (h : i < 9223372036854775808 ∧ j < 9223372036854775808) :
    (BitVec.ofNat 64 ((BitVec.ofInt 64 ((i : Int) + j) : BitVec 64) >>> (1 : Nat)).toNat).toInt = ((i + j) / 2 : Nat) := by
  rw [← middle _ i j rfl h, BitVec.ofInt_toInt]
theorem middle'' (i j : Nat) (h : i < 9223372036854775808 ∧ j < 9223372036854775808) :
    (BitVec.ofNat 64 ((BitVec.ofInt 64 (BitVec.ofInt 64 ((i : Int) + j)).toInt : BitVec 64) >>> (1 : Nat)).toNat).toInt = ((i + j) / 2 : Nat) := middle _ i j rfl h
/-- The middle as `i + (j-i)/2`. -/
theorem half (i j : Nat) (h : i ≤ j) : Int.tdiv ((j : Int) - i) 2 = ((j - i) / 2 : Nat) := by
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
theorem half_up (i j : Nat) (h : i ≤ j) : (i : Int) + ((j - i) / 2 : Nat) = ((i + j) / 2 : Nat) := by omega
/-- The middle as `(i+j)/2`, which wraps around in a very long list. -/
theorem half_sum (i j : Nat) : Int.tdiv ((i : Int) + j) 2 = ((i + j) / 2 : Nat) := by
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
theorem el_fold {α : Type} (xs : List α) (z : α) (i : Nat) : (xs[i]?).getD z = el xs z i := rfl
theorem next_place (i : Nat) : 1 + ((i : Int) - 1) = i := by omega
theorem next_place' (i : Nat) : (i : Int) - 1 + 1 = i := by omega
theorem back_place (i : Nat) : ((i + 1 : Nat) : Int) - 1 = i := by omega
theorem one_more (i : Nat) : (i : Int) + 1 = ((i + 1 : Nat) : Int) := rfl
theorem one_more' (i : Nat) : 1 + (i : Int) = ((i + 1 : Nat) : Int) := by omega
theorem before_place (i : Nat) : ((i : Int) - 1).toNat = i - 1 := by omega
theorem same_place (i : Nat) (h : 0 < i) : i - 1 + 1 = i := by omega
theorem one_less (i : Nat) (h : 0 < i) : (i : Int) - 1 = ((i - 1 : Nat) : Int) := by omega
theorem in_list (i n : Nat) : (0 ≤ (i : Int) ∧ (i : Int) < (n : Int)) = (i < n) := by apply propext; omega

theorem inserted {α : Type} (xs : List α) (x : α) (i : Nat) (h : i ≤ xs.length) : ∃ l : List α, l = xs.take i ++ [x] ++ xs.drop i ∧
    l.length = xs.length + 1 ∧ (∀ z, el l z i = x) ∧ (∀ z k, k < i → el l z k = el xs z k) ∧ (∀ z k, i < k → el l z k = el xs z (k - 1)) ∧
    (∀ z k, i ≤ k → el xs z k = el l z (k + 1)) ∧ (∀ a, a ∈ l → a ∈ xs ∨ a = x) := by
  have len : (xs.take i).length = i := by simp; omega
  refine ⟨_, rfl, by simp; omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro z; simp [el, List.append_assoc, len]
  · intro z k hk
    simp only [el, List.append_assoc]
    rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hk]
  · intro z k hk
    rw [el, List.append_assoc, List.getElem?_append_right (by omega), len, show k - i = k - i - 1 + 1 by omega]
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_drop]
    rw [show i + (k - i - 1) = k - 1 by omega]; rfl
  · intro z k hk
    rw [el, el, List.append_assoc, List.getElem?_append_right (by omega), len, show k + 1 - i = k - i + 1 by omega]
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_drop]
    rw [show i + (k - i) = k by omega]
  · intro a ha
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with (h | h) | h
    · exact .inl (List.mem_of_mem_take h)
    · exact .inr h
    · exact .inl (List.mem_of_mem_drop h)

theorem el_mem {α : Type} (xs : List α) (z : α) (i : Nat) (h : i < xs.length) : el xs z i ∈ xs := by
  rw [el, List.getElem?_eq_getElem h]; exact List.getElem_mem h

/-- Whether linear arithmetic can use this as it is. -/
partial def linear (p : Expr) : MetaM Bool := do
  match p.getAppFnArgs with
  | (``Not, #[a]) => linear a
  | (``False, #[]) => return true
  | (``And, #[a, b]) => return (← linear a) && (← linear b)
  | (``Eq, #[t, _, _]) => return t.isConstOf ``Nat || t.isConstOf ``Int
  | (n, #[t, _, _, _]) => return (n == ``LT.lt || n == ``LE.le || n == ``GT.gt || n == ``GE.ge) && (t.isConstOf ``Nat || t.isConstOf ``Int)
  | _ => return false

/-- A proof of `p` by linear arithmetic from `facts`. -/
def byNumbers? (facts : List Expr) (p : Expr) : MetaM (Option Expr) := do
  let saved ← saveState
  try
    let g ← mkFreshExprSyntheticOpaqueMVar p
    let (hs, last) ← if p.isAppOfArity ``Not 1 then do
        let (h, last) ← withDefault g.mvarId!.intro1 -- The simplifier does not open Not itself.
        pure ([mkFVar h], last)
      else match ← g.mvarId!.falseOrByContra with
        | some last => do
          let new ← last.withContext do return (← getLCtx).decls.toArray.reduceOption.back!.toExpr
          pure ([new], last)
        | none => return some (← instantiateMVars g)
    last.withContext do Omega.omega (hs ++ facts) last {}
    return some (← instantiateMVars g)
  catch _ => saved.restore; return none

/-- Whether to use a fact in every proof about numbers. That two elements differ only makes it slow. -/
def useful (p : Expr) : MetaM Bool := do
  if p.isAppOfArity ``Not 1 && p.appArg!.isAppOf ``Eq && (p.find? (·.isConstOf ``el)).isSome then return false
  linear p

/-- The hypotheses that linear arithmetic can use as they are. Others only cost time. -/
def plainFacts : MetaM (List Expr) := do
  let mut out := []
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← useful (← instantiateMVars d.type) then out := d.toExpr :: out
  return out

/-- Prove a goal about numbers from the hypotheses that are about numbers. -/
elab "numbers" : tactic => liftMetaFinishingTactic fun g => g.withContext do
  let type ← instantiateMVars (← g.getType)
  unless ← linear type do throwError "no numbers"
  let some h ← byNumbers? (← plainFacts) type | throwError "unknown"
  g.assign h

/-! ### Following the code -/

def lastName (n : Name) : String := match n with | .str _ s => s | _ => ""

/-- The definitions of the model that the proof opens. -/
def modelNames : MetaM (Array Name) := do
  let env ← getEnv
  let some i := env.getModuleIdx? `Model | throwError "no model"
  let own := env.header.moduleData[i.toNat]!.constNames.filter fun n =>
    let s := lastName n
    !(`Vergo).isPrefixOf n && (s == "implementation" || s == "entry" || s == "indexLimit" || (s.startsWith "ran" && (s.drop 3).isNat))
  return own ++ #[`Vergo.Run.bind, `Vergo.Outcome.bind, `Vergo.Outcome.bindOr, `Vergo.Time.after, `Vergo.Time.before, `Vergo.Time.equal, `Vergo.Time.zero_isZero].filter env.contains

def steps (inPass := true) : TacticM Syntax.Tactic := do
  let names : TSyntaxArray `Lean.Parser.Tactic.simpLemma ← (← modelNames).mapM fun n =>
    let i := mkIdent (`_root_ ++ n); `(Lean.Parser.Tactic.simpLemma| $i:ident)
  let less := mkIdent (if inPass then ``one_less else ``back_place)
  `(tactic| simp (disch := numbers) only [$names,*, next_place, next_place', back_place, one_more, one_more', before_place, same_place, $less:ident, middle', middle'', half, half_up, half_sum, wrap, el_fold, in_list,
    Int.toNat_natCast, Int.toNat_zero, Int.toNat_one, List.replicate_zero, List.nil_append, List.append_nil, List.drop_zero, List.take_length, if_pos, if_neg, ite_self,
    decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true', Bool.not_eq_true, Bool.not_eq_false, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false, eq_self, reduceCtorEq, reduceIte,
    ne_eq, Classical.not_not, true_and, and_true, false_and, and_false, or_false, false_or, or_true, true_or, not_true, not_false_eq_true, forall_const, false_implies, true_implies, and_self, Int.reduceNeg, Int.cast_ofNat_Int])

/-- `e` in its simplest form. This leaves functions alone, such as the code that follows a call: nothing is known
yet about its arguments, and it gets its turn after the call. -/
def tidy (e : Expr) (inPass := true) : TacticM Simp.Result := do
  let { ctx, simprocs, dischargeWrapper, .. } ← mkSimpContext (← steps inPass) false
  dischargeWrapper.with fun d => do
    let some d := d | throwError "no discharger"
    let all := Simp.mkMethods simprocs d (wellBehavedDischarge := false)
    let few := { all with pre := fun e => if e.isLambda then return .done { expr := e } else all.pre e }
    return (← Simp.main e ctx (methods := few)).1

theorem Ends.same {α : Type} {a b : Nat → α} {v : α} (h : ∀ f, a f = b f) (e : Ends b v) : Ends a v := by
  rw [show a = b from funext h]; exact e

/-- Bring the goal into its simplest form, or prove it if nothing is left. -/
def tidyGoal (inPass := true) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let type ← instantiateMVars (← g.getType)
  if let (``Ends, #[α, .lam _ nat e _, v]) := type.getAppFnArgs then
    let new? ← withLocalDeclD `fuel nat fun f => do
      let e := e.instantiate1 f
      let r ← tidy e inPass
      if r.expr == e then return none
      return some (← mkLambdaFVars #[f] r.expr, ← mkLambdaFVars #[f] (← r.getProof))
    let some (code, h) := new? | return
    let new ← mkFreshExprSyntheticOpaqueMVar (mkApp3 (mkConst ``Ends) α code v) (← g.getTag)
    g.assign (← mkAppM ``Ends.same #[h, new])
    replaceMainGoal [new.mvarId!]
  else
    let r ← tidy type inPass
    if r.expr.isConstOf ``True then
      g.assign (← mkOfEqTrue (← r.getProof))
      replaceMainGoal []
    else replaceMainGoal [← applySimpResultToTarget g type r]

/-- A way through a pass: what the loop does at its end. -/
inductive Tree where
  | next (args : Array Expr)
  | stop (value : Expr)
  | test (c dec : Expr) (yes no : Tree)
  deriving Inhabited

/-- Read what a pass does. The loop goes on where `e` is `next`. -/
partial def treeOf (next : Name) (e : Expr) : TacticM Tree := do
  let e := (← tidy e).expr
  if e.isAppOf next then return .next e.getAppArgs
  if let (``ite, #[_, c, dec, a, b]) := e.getAppFnArgs then
    if (e.find? (·.isConstOf next)).isSome then
      let yes ← withLocalDeclD `h c fun _ => treeOf next a
      let no ← withLocalDeclD `h (mkNot c) fun _ => treeOf next b
      return .test c dec yes no
  if (e.find? (·.isConstOf next)).isSome then throwError "a pass that calls a loop"
  return .stop e


/-- A pass as the theorems above describe it. -/
structure Pass where
  stops : Expr
  value? : Option Expr := none
  keeps : Expr := mkConst ``False
  adds? : Option Expr := none
  deriving Inhabited

def both (c dec : Expr) (a b : Option Expr) : MetaM (Option Expr) := match a, b with
  | some a, some b => if a == b then return some a else return some (← mkAppOptM ``ite #[none, c, dec, a, b])
  | some a, none | none, some a => return some a
  | none, none => return none

def eitherWay (c a b : Expr) : Expr :=
  let (yes, no) := (mkConst ``True, mkConst ``False)
  if a == b then a
  else if a == yes && b == no then c
  else if a == no && b == yes then mkNot c
  else mkOr (if a == yes then c else mkAnd c a) (if b == yes then mkNot c else mkAnd (mkNot c) b)

/-- `list` is the number of the loop variable that collects elements, and its value before the pass. -/
partial def Tree.pass (list : Option (Nat × Expr)) : Tree → MetaM Pass
  | .stop v => return { stops := mkConst ``True, value? := v }
  | .next args => do
    let some (i, l) := list | return { stops := mkConst ``False }
    let e := args[i]!
    if e == l then return { stops := mkConst ``False }
    if e.isAppOfArity ``HAppend.hAppend 6 && e.getArg! 4 == l then
      if let (``List.cons, #[_, x, rest]) := (e.getArg! 5).getAppFnArgs then
        if rest.isAppOf ``List.nil then return { stops := mkConst ``False, keeps := mkConst ``True, adds? := x }
    throwError "another change of a list"
  | .test c dec a b => do
    let (a, b) := (← a.pass list, ← b.pass list)
    return { stops := eitherWay c a.stops b.stops, value? := ← both c dec a.value? b.value?
             keeps := eitherWay c a.keeps b.keeps, adds? := ← both c dec a.adds? b.adds? }

partial def Tree.leaves : Tree → Array (Array Expr)
  | .next args => #[args]
  | .stop _ => #[]
  | .test _ _ a b => a.leaves ++ b.leaves

inductive Focus where
  | done
  | split (c : Expr)
  | loop (run : Expr)
  | stuck

partial def focus (e : Expr) : MetaM Focus := do
  let e := e.consumeMData
  let .const n _ := e.getAppFn | return .stuck
  if n == ``ite then return .split (e.getArg! 1)
  if lastName n == "run" then return .loop e
  if n == `Vergo.Run.bind || n == `Vergo.Outcome.bind || n == `Vergo.Outcome.bindOr then return ← focus (e.getArg! 2)
  if (lastName n).startsWith "ran" then return ← focus e.appArg!
  if let some m ← matchMatcherApp? e then return ← focus m.discrs[0]!
  return .done

syntax "at_pass" : tactic
/-- Prove the goal in each case of the conditions in it. -/
partial def eachCase (last : TacticM Unit) : TacticM Unit := do
  tidyGoal
  if (← getUnsolvedGoals).isEmpty then return
  let goal ← instantiateMVars (← (← getMainGoal).getType)
  -- The rule's own loop ends with other calls. Whatever they return, it does not go on.
  if let some (_, a, b) := goal.eq? then if let (some m, some n) := (← matchMatcherApp? a, ← matchMatcherApp? b) then
    if m.discrs == #[b] && n.discrs.size == 1 then
      let (xs, g) ← (← getMainGoal).generalize #[{ expr := n.discrs[0]! }]
      for s in ← g.cases xs[0]! do
        setGoals [s.mvarId]
        eachCase last
      return
  let some i := goal.find? fun e => e.isAppOfArity ``ite 5 && !(e.getArg! 1).hasLooseBVars | last
  let (yes, no) ← (← getMainGoal).byCases (i.getArg! 1) `h
  for g in [yes, no] do
    setGoals [g.mvarId]
    let h ← g.mvarId.withContext <| Term.exprToSyntax (mkFVar g.fvarId)
    evalTactic (← `(tactic| simp only [$h:term, if_true, if_false]))
    unless (← getUnsolvedGoals).isEmpty do eachCase last

/-- Prove `type` with `t`. -/
def prove (type : Expr) (t : TacticM Unit) : TacticM Expr := do
  let g ← mkFreshExprSyntheticOpaqueMVar type
  let saved ← getGoals
  setGoals [g.mvarId!]
  t
  let left ← getUnsolvedGoals
  unless left.isEmpty do throwError "unsolved:{indentD (goalsToMessageData left)}"
  setGoals saved
  instantiateMVars g

def constNat? (e : Expr) : Option Int := e.int?

/-- `n` if `e` is `(n : Int)`. -/
def castOf? (e : Expr) : MetaM (Option Expr) := do
  if let (``Nat.cast, #[_, _, n]) := e.getAppFnArgs then return n
  if let some k := e.int? then if 0 ≤ k then return mkNatLit k.toNat
  return none

/-- The number that a loop variable `s` is compared with, if `c` says when the loop goes on. -/
def limit? (s c : Expr) : Option (Expr × Bool) := match c.getAppFnArgs with
  | (``LT.lt, #[_, _, a, b]) => if a.occurs s || s.occurs a then some (b, true) else some (a, false)
  | (``GT.gt, #[_, _, b, a]) => if s.occurs a then some (b, true) else some (a, false)
  | (``GE.ge, #[_, _, a, b]) => if s.occurs a then some (mkIntSub b (mkIntLit 1), false) else none
  | (``LE.le, #[_, _, b, a]) => if s.occurs a then some (mkIntSub b (mkIntLit 1), false) else none
  | _ => none

/-- The theorem about the loop `run` in `Ends (fun f => e) v`. Its first two hypotheses say what a pass and the end do. -/
def pastLoop (run e v f : Expr) : TacticM Expr := do
  let name := run.getAppFn.constName!
  let ns := name.getPrefix
  let S ← inferType run
  let ctors := S.getAppFn.constName!
  let nextName := ctors ++ `next
  let args := run.getAppArgs
  let slots ← forallTelescope (← getConstInfo nextName).type fun xs _ => return xs.size
  let given := args[:args.size - slots - 1].toArray
  unless args[args.size - slots - 1]! == f do throwError "another fuel"
  let init := args[args.size - slots:].toArray
  let types ← init.mapM fun x => inferType x
  let stepAt (b : Expr) (ss : Array Expr) : MetaM Expr := do
    let some e ← unfoldDefinition? (mkAppN (mkConst (ns ++ `step)) (given.map (·.replaceFVar f b) ++ ss)) | throwError "no step"
    return e.headBeta
  let runAt (b f' : Expr) (ss : Array Expr) : Expr := mkAppN (mkConst name) (given.map (·.replaceFVar f b) ++ #[f'] ++ ss)
  -- The loop variables that change in a pass.
  let (lists, places) ← withLocalDeclsDND (types.mapIdx fun i t => (Name.mkSimple s!"s{i}", t)) fun ss => do
    let leaves := (← treeOf nextName (← stepAt f ss)).leaves
    let moves := (Array.range slots).filter fun i => leaves.any fun l => l[i]! != ss[i]!
    let lists := moves.filter fun i => types[i]!.isAppOfArity ``List 1
    let places := moves.filter fun i => types[i]!.isConstOf ``Int
    unless lists.size + places.size == moves.size && lists.size ≤ 1 && 1 ≤ places.size && places.size ≤ 2 do throwError "other loop variables"
    return (lists, places)
  let states (l? : Option Expr) (is : Array Expr) : Array Expr := Id.run do
    let mut out := init
    if let some l := l? then out := out.set! lists[0]! l
    for i in is, p in places do out := out.set! p i
    return out
  let α ← inferType v
  let nat := mkConst ``Nat
  let int := mkConst ``Int
  let C ← withLocalDeclD `s S fun s => do mkLambdaFVars #[s, f] (e.replace fun x => if x == run then some s else none)
  let cast (i : Expr) : MetaM Expr := mkAppOptM ``Nat.cast #[int, none, i]
  let exhausted := mkConst (ctors ++ `exhausted)
  let v1 := Level.zero
  let finish (h : Expr) (_ : Nat) : TacticM Expr := return h
  if places.size == 2 then
    unless lists.isEmpty && init[places[0]!]!.int? == some 0 do throwError "other places"
    let some n ← castOf? init[places[1]!]! | throwError "no size"
    let go ← withLocalDeclsDND #[(`b, nat), (`f, nat), (`i, int), (`j, int)] fun xs => mkLambdaFVars xs (runAt xs[0]! xs[1]! (states none xs[2:]))
    let less ← withLocalDeclsDND #[(`b, nat), (`i, nat), (`j, nat)] fun xs => do
      let (i, j) := (xs[1]!, xs[2]!)
      withLocalDeclD `h (← mkAppM ``LT.lt #[i, j]) fun _ => do
      withLocalDeclD `h (← mkAppM ``LE.le #[j, n]) fun _ => do
        let .test c _ yes no ← treeOf nextName (← stepAt xs[0]! (states none #[← cast i, ← cast j])) | throwError "no test"
        let mid ← mkAppM ``HDiv.hDiv #[mkNatAdd i j, mkNatLit 2]
        let (#[a], #[b]) := (yes.leaves, no.leaves) | throwError "another pass"
        let c := if a[places[0]!]! == (← cast i) && b[places[0]!]! != (← cast i) then mkNot c else c
        withLocalDeclD `k nat fun k => mkLambdaFVars #[k] (c.replace fun x => if x == mid then some k else none)
    let last ← withLocalDeclsDND #[(`b, nat), (`i, nat)] fun xs => do
      withLocalDeclD `h (← mkAppM ``LE.le #[xs[1]!, n]) fun _ => do
        mkLambdaFVars xs (← tidy (← stepAt xs[0]! (states none #[← cast xs[1]!, ← cast xs[1]!]))).expr
    return ← finish (mkAppN (mkConst ``halves) #[S, α, v, C, go, n, less, last]) 2
  let first := init[places[0]!]!
  let list? := lists[0]?
  let kind? : Option Expr ← list?.mapM fun l => do
    unless (← tidy init[l]!).expr.isAppOf ``List.nil do throwError "the list has elements"
    return types[l]!.appArg!
  let (c, goes) ← withLocalDeclD `s int fun s => do
    let .test c _ yes no ← treeOf nextName (← stepAt f (states none #[s])) | throwError "no end"
    let some (l, up) := limit? s c | throwError "another end {c}"
    let ends := if yes.leaves.isEmpty then yes else no
    if (yes.leaves.isEmpty == no.leaves.isEmpty) then throwError "another end {c}"
    let _ := ends
    return (l, up)
  if goes then
    let some n ← castOf? c | throwError "no size {c}"
    let start ← match first.int? with
      | some (-1) => pure true
      | some 0 => pure false
      | _ => throwError "another start"
    let place (i : Expr) : MetaM Expr := do
      let i ← cast i
      return if start then mkIntSub i (mkIntLit 1) else i
    let placeF ← withLocalDeclD `i nat fun i => do mkLambdaFVars #[i] (← place i)
    match kind? with
    | none =>
      let go ← withLocalDeclsDND #[(`b, nat), (`f, nat), (`i, int)] fun xs => mkLambdaFVars xs (runAt xs[0]! xs[1]! (states none #[xs[2]!]))
      let (q, stop) ← withLocalDeclsDND #[(`b, nat), (`i, nat)] fun xs => do
        withLocalDeclD `h (← mkAppM ``LT.lt #[xs[1]!, n]) fun _ => do
          let p ← (← treeOf nextName (← stepAt xs[0]! (states none #[← place xs[1]!]))).pass none
          return (← mkLambdaFVars #[xs[1]!] p.stops, ← mkLambdaFVars xs (p.value?.getD exhausted))
      let last ← withLocalDeclD `b nat fun b => do mkLambdaFVars #[b] (← tidy (← stepAt b (states none #[← place n]))).expr
      finish (mkAppN (mkConst ``up) #[S, α, v, C, go, n, placeF, q, stop, last]) 2
    | some β =>
      let l := types[list?.get!]!
      let go ← withLocalDeclsDND #[(`b, nat), (`f, nat), (`l, l), (`i, int)] fun xs => mkLambdaFVars xs (runAt xs[0]! xs[1]! (states xs[2]! #[xs[3]!]))
      let (q, keep, val, stop) ← withLocalDeclsDND #[(`b, nat), (`l, l), (`i, nat)] fun xs => do
        let i := xs[2]!
        withLocalDeclD `h (← mkAppM ``LT.lt #[i, n]) fun _ => do
          let p ← (← treeOf nextName (← stepAt xs[0]! (states xs[1]! #[← place i]))).pass (some (list?.get!, xs[1]!))
          let some x := p.adds? | throwError "nothing added"
          return (← mkLambdaFVars #[i] p.stops, ← mkLambdaFVars #[i] p.keeps, ← mkLambdaFVars #[i] x, ← mkLambdaFVars xs (p.value?.getD exhausted))
      let last ← withLocalDeclsDND #[(`b, nat), (`l, l)] fun xs => do mkLambdaFVars xs (← tidy (← stepAt xs[0]! (states xs[1]! #[← place n]))).expr
      finish (mkAppN (mkConst ``collect) #[S, α, β, v, C, go, n, placeF, q, keep, val, stop, last]) 2
  else
    unless list?.isNone do throwError "a list on the way down"
    let some lo := c.int? | throwError "another end"
    let (``HSub.hSub, #[_, _, _, _, n, k]) := first.getAppFnArgs | throwError "another start {first}"
    let (some n, some 1) := (← castOf? n, k.int?) | throwError "another start {first}"
    let lo := mkNatLit (lo + 1).toNat
    let go ← withLocalDeclsDND #[(`b, nat), (`f, nat), (`i, int)] fun xs => mkLambdaFVars xs (runAt xs[0]! xs[1]! (states none #[xs[2]!]))
    let (q, stop) ← withLocalDeclsDND #[(`b, nat), (`i, nat)] fun xs => do
      withLocalDeclD `h (← mkAppM ``LE.le #[lo, xs[1]!]) fun _ => do
      withLocalDeclD `h (← mkAppM ``LT.lt #[xs[1]!, n]) fun _ => do
        let p ← (← treeOf nextName (← stepAt xs[0]! (states none #[← cast xs[1]!]))).pass none
        return (← mkLambdaFVars #[xs[1]!] p.stops, ← mkLambdaFVars xs (p.value?.getD exhausted))
    let last ← withLocalDeclsDND #[(`b, nat), (`i, int)] fun xs => do
      withLocalDeclD `h (← mkAppM ``LE.le #[mkIntLit (-1), xs[1]!]) fun _ => do
      withLocalDeclD `h (← mkAppM ``LT.lt #[xs[1]!, ← cast lo]) fun _ => do
        mkLambdaFVars #[xs[0]!] (← tidy (← stepAt xs[0]! (states none #[xs[1]!]))).expr
    let _ := v1
    finish (mkAppN (mkConst ``down) #[S, α, v, C, go, n, lo, q, stop, last]) 2

/-- Use the theorem from `pastLoop`. Leaves a goal for each way in which the loop ends. -/
def useLoop (g : MVarId) (run h : Expr) : TacticM (List MVarId) := g.withContext do
  let name := run.getAppFn.constName!
  let (ms, _, _) ← forallMetaTelescope (← inferType h)
  g.assign (← mkExpectedTypeHint (mkAppN h ms) (← g.getType))
  let runName := mkIdent (`_root_ ++ name)
  let stepName := mkIdent (`_root_ ++ name.getPrefix ++ `step)
  for m in ms[:2].toArray do
    setGoals [m.mvarId!]
    evalTactic (← `(tactic| (intros; try dsimp only)))
    try evalTactic (← `(tactic| (rw [$runName:ident]; simp only [$stepName:ident])))
    catch _ => throwError "a pass of another kind{indentD (← getMainGoal)}"
    eachCase (evalTactic (← `(tactic| first | rfl | numbers | omega | grind)))
  return (ms[2:].toArray.map (·.mvarId!)).toList

/-- What to do next in the goal `Ends (fun f => e) v`. -/
inductive Next where
  | done
  | split (c : Expr)
  | loop (run h : Expr)

/-- Give a list that the code puts together a name, and say what its elements are. -/
partial def nameLists (g : MVarId) : TacticM MVarId := g.withContext do
  let e ← instantiateMVars (← g.getType)
  let some l := e.find? fun x => !x.hasLooseBVars && (match x.getAppFnArgs with
    | (``HAppend.hAppend, #[_, _, _, _, a, b]) => (match a.getAppFnArgs with
      | (``HAppend.hAppend, #[_, _, _, _, a, c]) => a.isAppOf ``List.take && c.isAppOf ``List.cons && c.appArg!.isAppOf ``List.nil && b.isAppOf ``List.drop && a.appArg! == b.appArg! && a.getArg! 1 == b.getArg! 1
      | _ => false)
    | _ => false) | return g
  let (xs, i, x) := (l.appArg!.appArg!, l.appArg!.getArg! 1, (l.getArg! 4).appArg!.getArg! 1)
  let small ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[i, ← mkAppM ``List.length #[xs]])
  setGoals [small.mvarId!]
  evalTactic (← `(tactic| omega))
  let all ← mkAppM ``inserted #[xs, x, i, small]
  setGoals [← g.assert `made (← inferType all) all]
  evalTactic (← `(tactic| (rintro ⟨l, same, size, here, low, high, moved, members⟩; rw [← same]; clear same)))
  let [g] ← getUnsolvedGoals | throwError "?"
  nameLists g

/-- Follow the code of the goal `Ends (fun f => e) v` until nothing depends on the fuel. -/
partial def follow (g : MVarId) (ends : IO.Ref (Array MVarId)) : TacticM Unit := do
  setGoals [g]
  tidyGoal false
  let [g] ← getUnsolvedGoals | return
  let named ← nameLists g
  if named != g then return ← follow named ends
  let next : Next ← g.withContext do
    let (``Ends, #[_, code, v]) := (← instantiateMVars (← g.getType)).getAppFnArgs | throwError "another goal"
    withLocalDeclD `fuel (mkConst ``Nat) fun f => do
      let e := code.beta #[f]
      match ← focus e with
      | .done => if e.containsFVar f.fvarId! then throwError "stuck at {e}" else return .done
      | .split c => if c.containsFVar f.fvarId! then throwError "stuck at {e}" else return .split c
      | .loop run => return .loop run (← pastLoop run e v f)
      | .stuck => throwError "stuck at {e}"
  match next with
  | .done =>
    let [g] ← g.apply (mkConst ``Ends.const) | throwError "?"
    ends.modify (·.push g)
  | .split c =>
    let (yes, no) ← g.withContext do g.byCases c `h
    for (g, h) in [(yes.mvarId, yes.fvarId), (no.mvarId, no.fvarId)] do
      setGoals [g]
      let h ← g.withContext <| Term.exprToSyntax (mkFVar h)
      evalTactic (← `(tactic| first | (exfalso; numbers) | (simp only [$h:term, if_true, if_false])))
      for g in ← getUnsolvedGoals do follow g ends
  | .loop run h =>
    for g in ← useLoop g run h do
      setGoals [g]
      evalTactic (← `(tactic| ((intros; try (rename_i kept; obtain ⟨from_, same, order, all, there, most⟩ := kept)); try dsimp only at *)))
      for g in ← getUnsolvedGoals do follow g ends

elab "follow_code" : tactic => do
  let g ← getMainGoal
  let others := (← getGoals).tail
  let ends ← IO.mkRef #[]
  Tactic.withoutRecover (follow g ends)
  setGoals ((← ends.get).toList ++ others)


theorem same_decide (p q : Prop) [Decidable p] [Decidable q] : (decide p = decide q) = (p ↔ q) := by
  apply propext; exact decide_eq_decide
theorem steady_before (r : Nat → Int) (n : Nat) (h : ∀ k, 1 ≤ k → k < n → ¬ r k < r (k - 1)) : ∀ i j, i ≤ j → j < n → r i ≤ r j :=
  steady r n fun i hi => by have := h (i + 1) (by omega) hi; rw [Nat.add_sub_cancel] at this; omega

/-! ### Elements in order

A rule may assume that a comparison of its inputs is transitive. Then each input has a number, and the order of
the numbers is the order of the inputs. -/

/-- The assumption `∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, cmp a b ≤ 0 → cmp b c ≤ 0 → cmp a c ≤ 0`, as `L` and `cmp`. -/
def orderOf? (t : Expr) : Option (Expr × Expr) := do
  let .forallE _ _ (.forallE _ mem (.forallE _ _ (.forallE _ _ (.forallE _ _ (.forallE _ _ (.forallE _ le _ _) _) _) _) _) _) _ := t | none
  guard (mem.isAppOf ``Membership.mem && le.isAppOfArity ``LE.le 4)
  let L := mem.getArg! 3
  let .app (.app cmp _) _ := le.getArg! 2 | none
  guard !(L.hasLooseBVars || cmp.hasLooseBVars)
  return (L, cmp)

/-- The elements that `e` reads: the list, the value for a place that is not there, and the place. Of a function from
places to places, the function and the place. -/
partial def reads (e : Expr) (out : Array (Expr × Expr × Expr) := #[]) : Array (Expr × Expr × Expr) :=
  let out := match e with
    | .app f a => reads a (reads f out)
    | .lam _ d b _ | .forallE _ d b _ => reads b (reads d out)
    | .mdata _ e => reads e out
    | _ => out
  let add (x : Expr × Expr × Expr) := if out.contains x then out else out.push x
  if e.isAppOfArity ``el 4 then add (e.getArg! 1, e.getArg! 2, e.getArg! 3)
  else match e with
    | .app (.fvar f) i => add (.fvar f, mkNatLit 0, i)
    | _ => out

/-- What a loop keeps of a sorted list is sorted. `r'` are the numbers of the elements that it keeps. -/
theorem kept_order (r : Nat → Int) (n : Nat) (h : ∀ i j, i ≤ j → j < n → r i ≤ r j) (p : Nat → Nat) (m : Nat)
    (order : ∀ a b, a < b → b < m → p a < p b) (r' : Nat → Int) (same : ∀ k, k < m → r' k = r (p k)) (Q : Nat → Prop)
    (from_ : ∀ k, k < m → p k < n ∧ Q k) : ∀ i j, i ≤ j → j < m → r' i ≤ r' j := by
  intro i j a b
  rw [same i (by omega), same j b]
  by_cases e : i = j
  · rw [e]; exact Int.le_refl _
  · have := order i j (by omega) b
    exact h _ _ (by omega) (from_ j b).1
/-- If it leaves out each element that is equal to the one before it, no two are equal. -/
theorem kept_strict (r : Nat → Int) (n : Nat) (h : ∀ i j, i ≤ j → j < n → r i ≤ r j) (p : Nat → Nat) (m : Nat)
    (order : ∀ a b, a < b → b < m → p a < p b) (r' : Nat → Int) (same : ∀ k, k < m → r' k = r (p k))
    (from_ : ∀ k, k < m → p k < n ∧ ((p k : Int) = 0 ∨ ¬ (p k : Int) = 0 ∧ ¬ r (p k) = r (p k - 1))) :
    ∀ i j, i < j → j < m → r' i < r' j := by
  intro i j a b
  rw [same i (by omega), same j b]
  have := order i j a b
  have ⟨x, y⟩ := from_ j b
  have := h (p i) (p j - 1) (by omega) (by omega)
  have := h (p j - 1) (p j) (by omega) (by omega)
  omega

/-- Say that a list is sorted if a loop kept its elements from a sorted list. Forget how, unless the goal or a fact
about a single element needs the other list. -/
elab "learn_kept" : tactic => withMainContext do
  let decls := (← getLCtx).decls.toArray.reduceOption.filter fun d => !d.isImplementationDetail
  let mut g ← getMainGoal
  for d in decls do
    -- `∀ i j, i ≤ j → j < n → r i ≤ r j`
    let .forallE x t (.forallE _ _ (.forallE _ le (.forallE _ lt last _) _) _) _ := d.type | continue
    unless le.isAppOfArity ``LE.le 4 && last.isAppOfArity ``LE.le 4 && (last.find? (·.isConstOf ``el)).isSome && !lt.appArg!.hasLooseBVars do continue
    let n := lt.appArg!
    let r := Expr.lam x t ((last.getArg! 2).lowerLooseBVars 3 3) .default
    for o in decls do
      let .forallE _ _ (.forallE _ _ (.forallE _ lt (.forallE _ small (.app _ (.app (.fvar p) _)) _) _) _) _ := o.type | continue
      unless lt.isAppOfArity ``LT.lt 4 do continue
      let m := small.appArg!
      let from? := decls.find? fun f => match f.type with
        | .forallE _ _ (.forallE _ small (.app (.app (.const ``And _) (.app _ n')) _) _) _ => n' == n && small.appArg! == m && f.type.containsFVar p
        | _ => false
      let some from_ := from? | continue
      for q in decls do
        let .forallE _ α (.forallE _ (.const ``Nat _) (.forallE _ small same _) _) _ := q.type | continue
        let some (_, a, b) := same.eq? | continue
        unless small.appArg! == m && (b.find? fun e => e.isApp && e.appFn! == .fvar p).isSome && a.containsFVar m.appArg!.fvarId! do continue
        let some z := (reads r.bindingBody!).findSome? fun (_, z, _) => some z | continue
        unless ← isDefEq (← inferType z) α do continue
        let same ← withLocalDeclD `k (mkConst ``Nat) fun k => do
          withLocalDeclD `h (← mkLt k m) fun h => mkLambdaFVars #[k, h] (mkApp3 q.toExpr z k h)
        let r' ← withLocalDeclD `k (mkConst ``Nat) fun k => do mkLambdaFVars #[k] (a.instantiateRev #[z, k, k])
        let start := mkAppN (mkConst ``kept_order) #[r, n, d.toExpr, .fvar p, m, o.toExpr, r', same]
        let strict := mkAppN (mkConst ``kept_strict) #[r, n, d.toExpr, .fvar p, m, o.toExpr, r', same, from_.toExpr]
        let proofs ← ([mkApp2 start (← mkFreshExprMVar none) from_.toExpr, strict].filterMapM fun h => do
          try check h; return some (← instantiateMVars h) catch _ => return none)
        if proofs.isEmpty then continue
        for h in proofs do
          (_, g) ← (← g.assert `ordered (← Core.betaReduce (← instantiateMVars (← inferType h))) h).intro1P
        -- Is the other list still of interest?
        let lists := (← (reads r.bindingBody!).filterM fun x => return (← inferType x.1).isAppOfArity ``List 1).map (·.1)
        let mentions (e : Expr) : Bool := e.containsFVar p || (reads e).any fun x => lists.contains x.1
        let mut needed := mentions (← instantiateMVars (← g.getType))
        for f in decls do if !f.type.isForall && (← isProp f.type) then needed := needed || mentions f.type
        unless needed do for f in decls.reverse do if f.type.isForall && (← isProp f.type) && mentions f.type then g ← g.tryClear f.fvarId
        replaceMainGoal [g]
        return

/-- Say that a sorted list is in order for all places, not only for neighbors. -/
elab "learn_order" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let .forallE x t (.forallE _ first (.forallE _ less no _) _) _ := d.type | continue
    unless first.isAppOfArity ``LE.le 4 && (first.getArg! 2).nat? == some 1 do continue
    let (some lt, (``LT.lt, #[_, _, _, n])) := (no.not?, less.getAppFnArgs) | continue
    let (``LT.lt, #[.const ``Int _, _, a, b]) := lt.getAppFnArgs | continue
    if n.hasLooseBVars then continue
    let r := Expr.lam x t (a.lowerLooseBVars 2 2) .default
    let before := mkNatSub (mkBVar 0) (mkNatLit 1)
    unless (r.beta #[before]) == b.lowerLooseBVars 2 2 do continue
    let h := mkApp3 (mkConst ``steady_before) r n d.toExpr
    let type ← Core.betaReduce (← inferType h)
    let g ← (← getMainGoal).assert `ordered type h
    let (_, g) ← g.intro1P
    replaceMainGoal [← g.clear d.fvarId]

/-- Clear the hypotheses with this name. -/
def forget (which : Name → Expr → MetaM Bool) : TacticM Unit := withMainContext do
  let mut g ← getMainGoal
  for d in (← getLCtx).decls.toArray.reduceOption.reverse do
    if d.isImplementationDetail then continue
    if ← which d.userName.eraseMacroScopes d.type then g ← g.tryClear d.fvarId
  replaceMainGoal [g]
elab "forget_order" : tactic => forget fun n _ => return n == `order
/-- Clear what is only known about an element and the one before it. -/
elab "forget_neighbors" : tactic => forget fun _ t => do
  let .forallE _ _ (.forallE _ _ (.forallE _ _ b _) _) _ := t | return false
  let k := mkBVar 2
  let reads (i : Expr) := (b.find? fun e => e.isAppOfArity ``el 4 && e.appArg! == i).isSome
  return reads k && reads (mkNatSub k (mkNatLit 1))
/-- Clear what says nothing, and what is known about each member of a list. -/
elab "forget_members" : tactic => forget fun _ t => do
  let .forallE _ _ b _ := t | return false
  if t.getForallBody.isConstOf ``True || t.getForallBody == mkNot (mkConst ``False) then return true
  return match b with | .forallE _ d _ _ => d.isAppOf ``Membership.mem | _ => false

/-- Say what the results in a goal such as `.done b = .done true` have to be. -/
elab "result_facts" : tactic => withMainContext do
  let some (_, a, _) := (← instantiateMVars (← (← getMainGoal).getType)).eq? | return
  let .const n _ := a.getAppFn | return
  let same := n ++ `injEq
  unless (← getEnv).contains same do return
  evalTactic (← `(tactic| (try simp only [$(mkIdent (`_root_ ++ same)):ident, decide_eq_true_eq, same_decide, Bool.not_eq_true', decide_eq_false_iff_not])))

/-- Members of the list `xs` that `e` mentions, with proofs. -/
def members (facts : List Expr) (known : List (Expr × Expr × Expr)) (e xs : Expr) : MetaM (List (Expr × Expr)) := do
  let mut out := known.filterMap fun (l, x, h) => if l == xs && x.occurs e then some (x, h) else none
  for (l, z, i) in reads e do
    if l != xs then continue
    if let some small ← byNumbers? facts (← mkLt i (← mkAppM ``List.length #[l])) then
      out := (← mkAppOptM ``el #[none, l, z, i], ← mkAppM ``el_mem #[l, z, i, small]) :: out
  return out

/-- Prove that `e` is in the list `L`, which joins inputs of the rule. -/
partial def member (facts : List Expr) (known : List (Expr × Expr × Expr)) (e L : Expr) : MetaM (Option Expr) := do
  match L.getAppFnArgs with
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) =>
    if let some h ← member facts known e a then return ← mkAppM ``List.mem_append_left #[b, h]
    let some h ← member facts known e b | return none
    mkAppM ``List.mem_append_right #[a, h]
  | (``List.cons, #[α, x, rest]) =>
    if ← withReducible (isDefEq e x) then return mkApp3 (mkConst ``List.mem_cons_self [Level.zero]) α x rest
    let some h ← member facts known e rest | return none
    mkAppM ``List.mem_cons_of_mem #[x, h]
  | (``List.nil, _) => return none
  | (``List.flatMap, #[_, _, f, xs]) =>
    for (x, inside) in ← members facts known e xs do
      let some h ← member facts known e (f.beta #[x]) | continue
      return ← mkAppOptM ``List.mem_flatMap_of_mem #[none, none, e, xs, f, x, inside, h]
    return none
  | _ => return (← members facts known e L).findSome? fun (x, h) => if x == e then some h else none

/-- The same for an element of a list that the code made from others. -/
partial def inInputs (facts : List Expr) (known : List (Expr × Expr × Expr)) (e L : Expr) (deep := 4) : MetaM (Option Expr) := do
  if let some h ← member facts known e L then return h
  if deep == 0 then return none
  let decls := (← getLCtx).decls.toArray.reduceOption.filter fun d => !d.isImplementationDetail
  for (l, z, i) in reads e do
    unless l.isFVar && (← inferType l).isAppOfArity ``List 1 do continue
    let x ← mkAppOptM ``el #[none, l, z, i]
    let whole ← kabstract e x
    let f := Expr.lam `x (← inferType x) whole .default
    let some small ← byNumbers? facts (← mkLt i (← mkAppM ``List.length #[l])) | continue
    let move (y same : Expr) (facts : List Expr) (known) : MetaM (Option Expr) := do
      let some h ← inInputs facts known (whole.instantiate1 y).headBeta L (deep - 1) | return none
      let goes ← withLocalDeclD `x (← inferType x) fun v => do mkLambdaFVars #[v] (← mkAppM ``Membership.mem #[L, whole.instantiate1 v])
      return some (← mkExpectedTypeHint (← mkEqMPR (← mkCongrArg goes same) h) (← mkAppM ``Membership.mem #[L, f.beta #[x]]))
    -- What is known about the places of `l`.
    let mut more := facts
    for d in decls do
      if let .forallE _ (.const ``Nat _) (.forallE _ p (.app (.app (.const ``And _) _) _) _) _ := d.type then
        if p.isAppOfArity ``LT.lt 4 && p.appArg! == (← mkAppM ``List.length #[l]) then
          more := (← mkAppM ``And.left #[mkApp2 d.toExpr i small]) :: more
    for d in decls do
      match d.type with
      | .forallE _ _ (.forallE _ mem (.app (.app (.const ``Or _) _) _) _) _ =>
        unless mem.isAppOfArity ``Membership.mem 5 && mem.getArg! 3 == l do continue
        let h := mkApp2 d.toExpr x (← mkAppM ``el_mem #[l, z, i, small])
        let or ← whnfR (← inferType h)
        let (inside, same) := (or.getArg! 0, or.getArg! 1)
        unless inside.isAppOfArity ``Membership.mem 5 && same.isAppOfArity ``Eq 3 do continue
        let left? ← withLocalDeclD `inside inside fun v => do
          let some h ← inInputs more ((inside.getArg! 3, x, v) :: known) e L (deep - 1) | return none
          return some (← mkLambdaFVars #[v] h)
        let right? ← withLocalDeclD `same same fun v => do
          let some h ← move same.appArg! v more known | return none
          return some (← mkLambdaFVars #[v] h)
        let (some left, some right) := (left?, right?) | continue
        return ← mkAppM ``Or.elim #[h, left, right]
      | .forallE _ _ (.forallE _ (.const ``Nat _) (.forallE _ p eq _) _) _ =>
        let some (_, a, _) := eq.eq? | continue
        unless a.isAppOfArity ``el 4 && a.getArg! 1 == l && a.appArg! == .bvar 1 && p.isAppOfArity ``LT.lt 4 && p.appArg! == (← mkAppM ``List.length #[l]) do continue
        let h := mkApp3 d.toExpr z i small
        let some (_, _, y) := (← inferType h).eq? | continue
        if let some h ← move y.headBeta h more known then return h
      | _ => continue
  return none

theorem order_less {α : Type} {L : List α} {cmp : α → α → Int} {rank : α → Int}
    (h : ∀ a ∈ L, ∀ b ∈ L, (cmp a b < 0 ↔ rank a < rank b) ∧ (cmp a b = 0 ↔ rank a = rank b)) (anti : ∀ a b, (cmp a b < 0 ↔ 0 < cmp b a))
    (a b : α) (ha : a ∈ L) (hb : b ∈ L) : ((cmp a b < 0) = (rank a < rank b) ∧ (0 < cmp a b) = (rank b < rank a)) ∧
      ((cmp a b = 0) = (rank a = rank b) ∧ (cmp a b ≤ 0) = (rank a ≤ rank b) ∧ (0 ≤ cmp a b) = (rank b ≤ rank a)) := by
  have x := h a ha b hb
  have y := h b hb a ha
  have p := anti a b
  have q := anti b a
  refine ⟨⟨propext x.1, propext (q.symm.trans y.1)⟩, propext x.2, propext ?_, propext ?_⟩ <;> omega

/-- `p` with each comparison of inputs as a comparison of their numbers, and a proof that it is the same. -/
partial def inNumbers (L cmp numbered : Expr) (p : Expr) (more : List Expr := []) : MetaM Simp.Result := do
  let facts := more ++ (← plainFacts)
  let mut pairs : Array (Expr × Expr) := #[]
  let rec visit (e : Expr) (out : Array (Expr × Expr)) : Array (Expr × Expr) :=
    if e.isApp && e.getAppNumArgs == cmp.getAppNumArgs + 2 && e.appFn!.appFn! == cmp then
      if e.hasLooseBVars || out.contains (e.appFn!.appArg!, e.appArg!) then out else out.push (e.appFn!.appArg!, e.appArg!)
    else match e with
      | .app f a => visit a (visit f out)
      | .lam _ d b _ | .forallE _ d b _ => visit b (visit d out)
      | .mdata _ e => visit e out
      | _ => out
  pairs := visit p #[]
  let mut thms : SimpTheorems := {}
  for (a, b) in pairs do
    let some ha ← inInputs facts [] a L | continue
    let some hb ← inInputs facts [] b L | continue
    thms ← thms.add (.other `order) #[] (mkAppN numbered #[a, b, ha, hb])
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  return (← Meta.simp p ctx).1

/-- Give the inputs numbers in place of the assumption, and compare these. -/
elab "learn_ranks" : tactic => withMainContext do
  let decls := (← getLCtx).decls.toArray.reduceOption.filter fun d => !d.isImplementationDetail
  let some (h, L, cmp) := decls.findSome? fun d => (orderOf? d.type).map fun (L, cmp) => (d, L, cmp) | return
  let facts := cmp.getAppFn.constName!
  let factsName := mkIdent (`_root_ ++ (facts.getPrefix ++ Name.mkSimple (lastName facts ++ "_facts")))
  let anti ← prove (← withLocalDeclsDND #[(`a, (← inferType L).appArg!), (`b, (← inferType L).appArg!)] fun xs => do
      let lt ← mkAppM ``LT.lt #[mkApp2 cmp xs[0]! xs[1]!, mkIntLit 0]
      let gt ← mkAppM ``LT.lt #[mkIntLit 0, mkApp2 cmp xs[1]! xs[0]!]
      mkForallFVars xs (mkIff lt gt))
    (evalTactic (← `(tactic| (intro a b; have := @$factsName a b; omega))))
  let some_ ← mkAppM ``ranks #[L, cmp, anti, h.toExpr]
  let g ← (← getMainGoal).assert `ranks (← inferType some_) some_
  let (v, g) ← g.intro1P
  let #[s] ← g.cases v | throwError "?"
  let (rank, numbers) := (s.fields[0]!, s.fields[1]!)
  let g ← s.mvarId.tryClear h.fvarId
  g.withContext do
    let numbered ← mkAppM ``order_less #[numbers, anti]
    let mut g := g
    for d in decls do
      if d.fvarId == h.fvarId || !(← isProp d.type) then continue
      let type ← instantiateMVars d.type
      if (type.find? fun e => e == cmp).isSome then
        -- What comes before the first comparison helps to show that places are inside.
        let mut n : Nat := 0
        let mut rest := type
        while rest.isForall && (rest.bindingDomain!.find? fun e => e == cmp).isNone do
          rest := rest.bindingBody!
          n := n + 1
        let new? ← forallBoundedTelescope type (some n) fun xs body => do
          let whole := mkAppN d.toExpr xs
          let more ← if body.isAppOfArity ``And 2 then pure [← mkAppM ``And.left #[whole]] else pure []
          let r ← inNumbers L cmp numbered body more
          if r.expr == body then return none
          let proof ← mkEqMP (← r.getProof) whole
          return some (← mkForallFVars xs r.expr, ← mkLambdaFVars xs proof)
        if let some (type, proof) := new? then
          (_, g) ← (← (← g.tryClear d.fvarId).assert d.userName type proof).intro1P
      else
        -- Equal elements have the same number.
        let new? ← forallTelescope type fun xs body => do
          let some (α, _, _) := body.eq? | return none
          unless ← isDefEq α (← inferType L).appArg! do return none
          let proof ← mkCongrArg rank (mkAppN d.toExpr xs)
          return some (← mkForallFVars xs (← inferType proof), ← mkLambdaFVars xs proof)
        if let some (type, proof) := new? then
          (_, g) ← (← g.assert `numbered type proof).intro1P
    g.withContext do
      let r ← inNumbers L cmp numbered (← instantiateMVars (← g.getType))
      replaceMainGoal [← applySimpResultToTarget g (← g.getType) r]

/-- What the facts for all places say about the places that are mentioned. -/
structure Places where
  /-- The facts for single places, with proofs. -/
  facts : Array (Expr × Expr) := #[]
  /-- A comparison of places that decides whether one of them applies. -/
  open? : Option Expr := none

/-- Whether this only compares places. -/
def aboutPlaces (p : Expr) : Bool := (p.find? (·.isConstOf ``el)).isNone && !p.isAppOf ``Not && (p.find? (·.isConstOf ``Nat)).isSome

/-- The answers so far to questions about places: a proof, or `none` if there is none. -/
abbrev Answers := Std.HashMap Expr (Option Expr)

/-- `byNumbers?`, but each question only once. -/
def ask (answers : IO.Ref Answers) (facts : List Expr) (p : Expr) : MetaM (Option Expr) := do
  if let some answer := (← answers.get)[p]? then return answer
  let answer ← byNumbers? facts p
  answers.modify (·.insert p answer)
  return answer

/-- Use what is known for all places for each place that the goal or another fact mentions. -/
def usePlaces (g : MVarId) (rounds : Nat) (answers : IO.Ref Answers) : TacticM Places := g.withContext do
  let decls := (← getLCtx).decls.toArray.reduceOption.filter fun d => !d.isImplementationDetail
  let types ← decls.mapM fun d => return (d.toExpr, ← instantiateMVars d.type)
  let props ← types.filterM fun (_, t) => isProp t
  let (all, ground) := props.partition fun (_, t) => t.isForall && t.bindingBody!.hasLooseBVars
  -- What the values of elements are says nothing about places.
  let mut facts := []
  for (h, t) in ground do
    if (← useful t) && (t.find? (·.isConstOf ``el)).isNone then facts := h :: facts
  let mut done : Array Expr := #[]
  let mut out : Places := {}
  let mut places : Array (Expr × Expr × Expr) := #[]
  let mut new := (ground.map (·.2)).push (← instantiateMVars (← g.getType))
  for round in [0:rounds] do
    for t in new do for p in reads t do
      if places.contains p || p.1.hasLooseBVars || p.2.2.hasLooseBVars then continue
      if !(← inferType p.2.2).isConstOf ``Nat then continue
      -- Another way to write a place adds nothing.
      let mut known := false
      for (l, _, i) in places do
        if known || l != p.1 || i == p.2.2 then continue
        let same ← mkEq p.2.2 i
        if let some h ← ask answers facts same then
          known := true
          unless done.contains same do
            done := done.push same
            out := { out with facts := out.facts.push (same, h) }
      unless known do places := places.push p
    new := #[]
    for (h, t) in all do
      -- The values for each variable of the fact.
      let choices ← forallTelescope t fun xs body => do
        let mut hyps := #[body]
        let mut vars := #[]
        for x in xs do
          let type ← inferType x
          if ← isProp type then hyps := hyps.push type else vars := vars.push x
        let inside := hyps.flatMap (reads ·)
        vars.mapM fun x => do
          let mut values := #[]
          let type ← inferType x
          if !type.isConstOf ``Nat || inside.any (·.2.1 == x) then
            for (l, z, _) in places do
              if !l.isFVar || (← inferType l).isAppOfArity ``List 1 then
                if (← inferType z) == type && !values.contains z then values := values.push z
            return values
          for (l, _, i) in inside do
            if vars.any fun y => l.containsFVar y.fvarId! then continue
            for (l', _, i') in places do
              if l' != l then continue
              if i == x && !values.contains i' then values := values.push i'
          return values
      let mut each : Array (Array Expr) := #[#[]]
      for values in choices do each := each.flatMap fun xs => values.map xs.push
      for xs in each do
        let mut proof := mkAppN h xs
        let mut type ← instantiateForall t xs
        let mut held := false
        while type.isArrow do
          let p := type.bindingDomain!
          unless ← linear p do break
          if (← ask answers facts (mkNot p)).isSome then held := true; break
          let some a ← ask answers facts p | do
            if out.open?.isNone && round + 1 < rounds && aboutPlaces p then out := { out with open? := p }
            break
          proof := mkApp proof a
          type := type.bindingBody!
        if held || done.contains type then continue
        done := done.push type
        new := new.push type
        out := { out with facts := out.facts.push (type, proof) }
    if new.isEmpty then break
  return out

/-- Close the goal by looking at the places that it mentions, and at each order that they can have. -/
partial def closeAt (depth : Nat) (last : TacticM Unit) (known : Answers := {}) : TacticM Unit := do
  let g ← getMainGoal
  let answers ← IO.mkRef known
  let found ← usePlaces g 3 answers
  -- Most cases need only numbers.
  let easy ← g.withContext do
    let mut facts ← plainFacts
    for (type, proof) in found.facts do if ← useful type then facts := proof :: facts
    let type ← instantiateMVars (← g.getType)
    if ← linear type then byNumbers? facts type else (← byNumbers? facts (mkConst ``False)).mapM (mkFalseElim type ·)
  if let some h := easy then g.assign h; return
  if let some c := if depth > 0 then found.open? else none then
    let (yes, no) ← g.byCases c `place
    -- With another fact, what had a proof still has it.
    let known := (← answers.get).filter fun _ h => h.isSome
    for g in [yes.mvarId, no.mvarId] do
      setGoals [g]
      closeAt (depth - 1) last known
    return
  let mut g := g
  for (type, proof) in found.facts do
    (_, g) ← (← g.assert `at_place type proof).intro1P
  setGoals [g]
  last

/-- Clear what is known for all places. -/
elab "forget_places" : tactic => forget fun _ t => do
  let .forallE _ d b _ := t | return false
  return b.hasLooseBVars && !(← isProp d)

elab "close_at " "(" t:tacticSeq ")" : tactic => closeAt 6 (evalTactic t)
macro "close_lists" : tactic => `(tactic| (result_facts <;> learn_ranks <;> learn_order <;> learn_kept <;> forget_neighbors <;> forget_members <;> first | with_reducible rfl | exact True.intro | (close_at (forget_places; (try simp only [and_imp, forall_const] at *); first | omega | grind))))
/-- Prove a rule about lists: follow it past its loops, then look at each place that is left. -/
macro "list_rule" : tactic => `(tactic| (refine RuleLists.Ends.fuel ?_; follow_code <;> close_lists))

end RuleLists
