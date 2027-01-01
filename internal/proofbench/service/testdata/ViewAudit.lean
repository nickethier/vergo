theorem visible_length {α : Type} {b : Option (List α)} {i n c : Nat} {xs : List α}
    (h : visible b i n c = some xs) : xs.length = n := by
  simp only [visible] at h
  split at h
  · rename_i valid
    cases h
    simp only [List.length_take, List.length_drop]
    omega
  · contradiction

example : visible (α := Nat) none 0 0 1 = none := by decide
example : visible (some [1,2]) 0 2 1 = none := by decide
example : visible (some [1,2]) 1 1 2 = none := by decide

-- Bounds and exact projection, including nil. Equality of two views'
-- backing values is sufficient here only because neither call can write.
theorem checked {α : Type} (b : Option (List α)) (i n c : Nat) :
    (visible b i n c = none ↔ ¬ (n ≤ c ∧ i + c ≤ (b.getD []).length)) ∧
    (∀ xs, visible b i n c = some xs →
      xs.length = n ∧ xs = ((b.getD []).drop i).take n) := by
  constructor
  · simp only [visible]
    split <;> simp_all
  · intro xs h
    refine ⟨visible_length h, ?_⟩
    simp only [visible] at h
    split at h
    · exact (Option.some.inj h).symm
    · contradiction
#print axioms checked
