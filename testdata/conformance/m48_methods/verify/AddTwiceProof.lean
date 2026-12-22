import Contract

theorem proved : Contract := by
  intro c i n low high
  simp only [indexLimit] at low high
  by_cases h : 0 ≤ i ∧ i.toNat < 4
  · have bounds : 0 ≤ i ∧ i < (4 : Int) := by omega
    simp only [implementation, Callee0.implementation, h, bounds, and_self, ↓reduceDIte, ↓reduceIte,
      Vergo.Outcome.bind]
    congr 2
    · simp [h.2]
    · congr 1
      · ext j
        simp [Vector.getElem_setIfInBounds, Vector.getElem_set]
        split <;> simp_all
      · simp only [BitVec.toInt_ofInt, Int.bmod]
        omega
  · have bounds : ¬ (0 ≤ i ∧ i < (4 : Int)) := by omega
    simp only [implementation, Callee0.implementation, h, bounds, ↓reduceDIte, ↓reduceIte,
      Vergo.Outcome.bind]
