import Contract

theorem proved : Contract := by
  intro a slot
  by_cases p : slot = 0
  · subst p
    simp [implementation, Callee0.implementation, Vergo.Outcome.bind, BitVec.add_assoc]
  · by_cases q : slot = 1
    · subst q
      simp [implementation, Callee0.implementation, Vergo.Outcome.bind, BitVec.add_assoc]
    · have bounds : ¬ (0 ≤ slot ∧ slot < 2) := by omega
      simp only [implementation, Callee0.implementation, bounds, p, q, ↓reduceIte, Vergo.Outcome.bind]
