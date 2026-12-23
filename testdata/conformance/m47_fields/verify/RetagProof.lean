import Contract

theorem proved : Contract := by
  intro a i x
  by_cases h : 0 ≤ i ∧ i.toNat < 2
  · have bounds : 0 ≤ i ∧ i < (2 : Int) := by omega
    simp [implementation, h, bounds]
    ext j
    simp [Vector.getElem_setIfInBounds, Vector.getElem_set]
  · have bounds : ¬ (0 ≤ i ∧ i < (2 : Int)) := by omega
    simp only [implementation, h, bounds, ↓reduceDIte, ↓reduceIte]
