/- slices.Compact keeps the first element of each run of equal ones. -/
namespace Vergo

def compactAfter {α : Type} [DecidableEq α] (last : α) : List α → List α
  | [] => []
  | x :: xs => if x = last then compactAfter last xs else x :: compactAfter x xs

def compact {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => x :: compactAfter x xs

theorem compactAfter_sublist {α : Type} [DecidableEq α] : ∀ (last : α) (xs : List α), (compactAfter last xs).Sublist xs
  | _, [] => .slnil
  | last, x :: xs => by
    unfold compactAfter; split
    · exact (compactAfter_sublist last xs).cons x
    · exact (compactAfter_sublist x xs).cons₂ x

theorem compact_sublist {α : Type} [DecidableEq α] : ∀ xs : List α, (compact xs).Sublist xs
  | [] => .slnil
  | x :: xs => (compactAfter_sublist x xs).cons₂ x

theorem compactAfter_mem {α : Type} [DecidableEq α] (a : α) : ∀ (last : α) (xs : List α), a ∈ last :: compactAfter last xs ↔ a ∈ last :: xs
  | _, [] => by simp [compactAfter]
  | last, x :: xs => by
    unfold compactAfter; split
    · rename_i same; subst same
      have := compactAfter_mem a x xs
      simp only [List.mem_cons] at this ⊢; grind
    · have := compactAfter_mem a x xs
      simp only [List.mem_cons] at this ⊢; grind

theorem compact_mem {α : Type} [DecidableEq α] (xs : List α) (a : α) : a ∈ compact xs ↔ a ∈ xs := by
  cases xs with
  | nil => rfl
  | cons x xs => exact compactAfter_mem a x xs

theorem compactAfter_next {α : Type} [DecidableEq α] : ∀ (last : α) (xs : List α) (i : Nat) (h : i + 1 < (last :: compactAfter last xs).length),
    (last :: compactAfter last xs)[i]'(by omega) ≠ (last :: compactAfter last xs)[i + 1]
  | _, [], i, h => by simp [compactAfter] at h
  | last, x :: xs, i, h => by
    by_cases same : x = last
    · have : compactAfter last (x :: xs) = compactAfter last xs := by rw [compactAfter, if_pos same]
      simp only [this] at h ⊢
      exact compactAfter_next last xs i h
    · have : compactAfter last (x :: xs) = x :: compactAfter x xs := by rw [compactAfter, if_neg same]
      simp only [this] at h ⊢
      cases i with
      | zero => simpa using fun e => same e.symm
      | succ i => exact compactAfter_next x xs i (by simpa using h)

theorem compact_next {α : Type} [DecidableEq α] : ∀ (xs : List α) (i : Nat) (h : i + 1 < (compact xs).length),
    (compact xs)[i]'(by omega) ≠ (compact xs)[i + 1]
  | [], i, h => by simp [compact] at h
  | x :: xs, i, h => compactAfter_next x xs i h

/-- Without repetitions next to each other, an ordered list has none at all. -/
theorem compact_strict {α : Type} [DecidableEq α] {r : α → α → Prop} {xs : List α} (h : xs.Pairwise r)
    (anti : ∀ a b, r a b → r b a → a = b) : (compact xs).Pairwise fun a b => r a b ∧ a ≠ b := by
  have order := List.pairwise_iff_getElem.mp (h.sublist (compact_sublist xs))
  refine List.pairwise_iff_getElem.mpr fun i j hi hj lt => ⟨order i j hi hj lt, fun same => ?_⟩
  by_cases next : j = i + 1
  · subst next; exact compact_next xs i hj same
  · have low := order i (i + 1) hi (by omega) (by omega)
    have high := order (i + 1) j (by omega) hj (by omega)
    exact compact_next xs i (by omega) (anti _ _ low (same ▸ high))

end Vergo
