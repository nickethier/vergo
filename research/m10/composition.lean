
-- Derive all observations from the three audited contracts.
theorem swapPreservesLength (xs : List Nat) (i j : Int)
    (h : 0 ≤ i ∧ i < xs.length ∧ 0 ≤ j ∧ j < xs.length) :
    (Exchange.implementation xs i j).bind Size.implementation = Size.implementation xs := by
  obtain ⟨ys, swapped, size, _⟩ := if_pos h ▸ Exchange.proved xs i j
  rw [swapped, Option.bind_some, Size.proved, Size.proved, size]

theorem swapTwice (xs : List Nat) (i j : Int)
    (h : 0 ≤ i ∧ i < xs.length ∧ 0 ≤ j ∧ j < xs.length) :
    (Exchange.implementation xs i j).bind (fun ys => Exchange.implementation ys i j) = some xs := by
  have first := Exchange.proved xs i j
  rw [if_pos h] at first
  obtain ⟨ys, swapped, size, view⟩ := first
  have second := Exchange.proved ys i j
  rw [size, if_pos h] at second
  obtain ⟨zs, restored, _, view'⟩ := second
  rw [swapped]
  change Exchange.implementation ys i j = some xs
  rw [restored]
  congr 1
  apply List.ext_getElem?
  intro k
  rw [view', view, view, view]
  by_cases a : k = i.toNat <;> by_cases b : k = j.toNat <;> simp_all [eq_comm]

theorem comparisonAfterSwap (xs : List Nat) (i j : Int)
    (h : 0 ≤ i ∧ i < xs.length ∧ 0 ≤ j ∧ j < xs.length) :
    (Exchange.implementation xs i j).bind (fun ys => Earlier.implementation ys i j) =
      Earlier.implementation xs j i := by
  have first := Exchange.proved xs i j
  rw [if_pos h] at first
  obtain ⟨ys, swapped, size, view⟩ := first
  rw [swapped]
  change Earlier.implementation ys i j = Earlier.implementation xs j i
  rw [Earlier.proved, Earlier.proved, size, if_pos h, if_pos (by omega), view, view]
  by_cases e : j.toNat = i.toNat <;> simp [e]
