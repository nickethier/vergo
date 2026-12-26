namespace Vergo.Sort

/- What Vergo trusts Go's sort functions to return. Their code is not translated. -/

def insert {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insert le x ys

/-- The elements in order. Elements that `le` cannot tell apart keep their places. -/
def sort {α : Type} (le : α → α → Bool) (xs : List α) : List α := xs.foldr (insert le) []

theorem insert_perm {α : Type} (le : α → α → Bool) (x : α) : ∀ ys : List α, (insert le x ys).Perm (x :: ys)
  | [] => .refl _
  | y :: ys => by
    unfold insert
    split
    · exact .refl _
    · exact ((insert_perm le x ys).cons y).trans (.swap x y ys)

theorem sort_perm {α : Type} (le : α → α → Bool) : ∀ xs : List α, (sort le xs).Perm xs
  | [] => .refl _
  | x :: xs => (insert_perm le x _).trans ((sort_perm le xs).cons x)

theorem insert_ordered {α : Type} (le : α → α → Bool) (x : α) : ∀ ys : List α,
    (∀ a ∈ x :: ys, ∀ b ∈ x :: ys, le a b = false → le b a = true) →
    (∀ a ∈ x :: ys, ∀ b ∈ x :: ys, ∀ c ∈ x :: ys, le a b = true → le b c = true → le a c = true) →
    ys.Pairwise (fun a b => le a b = true) → (insert le x ys).Pairwise (fun a b => le a b = true)
  | [], _, _, _ => List.pairwise_singleton _ _
  | y :: ys, total, trans, h => by
    have ⟨low, rest⟩ := List.pairwise_cons.mp h
    unfold insert
    split
    · rename_i first
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, h⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact first
      · exact trans x (by simp) y (by simp) z (by simp [hz]) first (low z hz)
    · rename_i second
      have second := total x (by simp) y (by simp) (Bool.eq_false_iff.mpr second)
      have inside : ∀ a, a ∈ x :: ys → a ∈ x :: y :: ys := by
        intro a ha; rcases List.mem_cons.mp ha with rfl | ha <;> simp [*]
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, insert_ordered le x ys
        (fun a ha b hb => total a (inside a ha) b (inside b hb))
        (fun a ha b hb c hc => trans a (inside a ha) b (inside b hb) c (inside c hc)) rest⟩
      rcases List.mem_cons.mp ((insert_perm le x ys).mem_iff.mp hz) with rfl | hz
      · exact second
      · exact low z hz

theorem sort_ordered {α : Type} (le : α → α → Bool) : ∀ xs : List α,
    (∀ a ∈ xs, ∀ b ∈ xs, le a b = false → le b a = true) →
    (∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, le a b = true → le b c = true → le a c = true) →
    (sort le xs).Pairwise (fun a b => le a b = true)
  | [], _, _ => .nil
  | x :: xs, total, trans => by
    have inside : ∀ a, a ∈ x :: sort le xs → a ∈ x :: xs := fun a ha =>
      ((sort_perm le xs).cons x).mem_iff.mp ha
    exact insert_ordered le x _ (fun a ha b hb => total a (inside a ha) b (inside b hb))
      (fun a ha b hb c hc => trans a (inside a ha) b (inside b hb) c (inside c hc))
      (sort_ordered le xs (fun a ha b hb => total a (by simp [ha]) b (by simp [hb]))
        (fun a ha b hb c hc => trans a (by simp [ha]) b (by simp [hb]) c (by simp [hc])))

/-- Sorting changes nothing in a list that is in order. -/
theorem sort_same {α : Type} {le : α → α → Bool} : ∀ {xs : List α}, xs.Pairwise (fun a b => le a b = true) → sort le xs = xs
  | [], _ => rfl
  | x :: xs, h => by
    have ⟨low, rest⟩ := List.pairwise_cons.mp h
    show insert le x (sort le xs) = _
    rw [sort_same rest]
    cases xs with
    | nil => rfl
    | cons y ys => rw [insert, if_pos (low y (by simp))]

/-- Whether `less` is an order on the elements of `xs` in which some can be tied:
Go calls it a strict weak ordering. -/
def Order {α : Type} (less : α → α → Bool) (xs : List α) : Prop :=
  (∀ a ∈ xs, ∀ b ∈ xs, less a b = true → less b a = false) ∧
  (∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, less a b = false → less b c = false → less a c = false)

theorem order_sort {α : Type} {less : α → α → Bool} {xs : List α} (h : Order less xs) :
    (sort (fun a b => !less b a) xs).Pairwise (fun a b => less b a = false) := by
  have := sort_ordered (fun a b => !less b a) xs
    (fun a ha b hb no => by
      simp only [Bool.not_eq_false', Bool.not_eq_true'] at *; exact h.1 b hb a ha no)
    (fun a ha b hb c hc x y => by
      simp only [Bool.not_eq_true'] at *; exact h.2 c hc b hb a ha y x)
  simpa only [Bool.not_eq_true'] using this

/-- A sort that says nothing about ties. The number tells Go's functions apart,
because two of them can put ties in different places. -/
opaque unstableResult {α : Type} (_function : Nat) (less : α → α → Bool) (xs : List α) :
    { ys : List α // ys.Perm xs ∧ (Order less xs → ys.Pairwise (fun a b => less b a = false)) } :=
  ⟨sort (fun a b => !less b a) xs, sort_perm _ xs, order_sort⟩

def unstable {α : Type} (function : Nat) (less : α → α → Bool) (xs : List α) : List α := (unstableResult function less xs).1

theorem unstable_perm {α : Type} (n : Nat) (less : α → α → Bool) (xs : List α) : (unstable n less xs).Perm xs :=
  (unstableResult n less xs).2.1

theorem unstable_ordered {α : Type} (n : Nat) {less : α → α → Bool} {xs : List α} (h : Order less xs) :
    (unstable n less xs).Pairwise (fun a b => less b a = false) := (unstableResult n less xs).2.2 h

/-- A sort that keeps ties in place. If `less` is no order, it only keeps the elements. -/
opaque stableResult {α : Type} (_function : Nat) (less : α → α → Bool) (xs : List α) :
    { ys : List α // ys.Perm xs ∧ (Order less xs → ys = sort (fun a b => !less b a) xs) } :=
  ⟨sort (fun a b => !less b a) xs, sort_perm _ xs, fun _ => rfl⟩

def stable {α : Type} (function : Nat) (less : α → α → Bool) (xs : List α) : List α := (stableResult function less xs).1

theorem stable_perm {α : Type} (n : Nat) (less : α → α → Bool) (xs : List α) : (stable n less xs).Perm xs :=
  (stableResult n less xs).2.1

theorem stable_eq {α : Type} (n : Nat) {less : α → α → Bool} {xs : List α} (h : Order less xs) :
    stable n less xs = sort (fun a b => !less b a) xs := (stableResult n less xs).2.2 h

theorem stable_ordered {α : Type} (n : Nat) {less : α → α → Bool} {xs : List α} (h : Order less xs) :
    (stable n less xs).Pairwise (fun a b => less b a = false) := by
  rw [stable_eq n h]; exact order_sort h

theorem stable_same {α : Type} (n : Nat) {less : α → α → Bool} {xs : List α} (h : Order less xs)
    (ordered : xs.Pairwise (fun a b => less b a = false)) : stable n less xs = xs := by
  rw [stable_eq n h]
  exact sort_same (by simpa only [Bool.not_eq_true'] using ordered)

end Vergo.Sort
