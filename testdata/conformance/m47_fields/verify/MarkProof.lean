import Contract

theorem proved : Contract := by
  intro l kind
  by_cases h : 0 ≤ kind ∧ kind.toNat < 4
  · have bounds : 0 ≤ kind ∧ kind < (4 : Int) := by omega
    simp [implementation, h, bounds]
    ext j
    simp [Vector.getElem_setIfInBounds, Vector.getElem_set]
  · have bounds : ¬ (0 ≤ kind ∧ kind < (4 : Int)) := by omega
    simp only [implementation, h, bounds, ↓reduceDIte, ↓reduceIte]
