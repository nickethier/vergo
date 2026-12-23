import Contract

theorem proved : Contract := by
  intro l size
  simp only [indexLimit] at size
  by_cases h : 0 ≤ l.f_pos ∧ l.f_pos.toNat < l.f_input.length
  · have below : ¬ l.f_pos ≥ (l.f_input.length : Int) := by omega
    have bounds : 0 ≤ l.f_pos ∧ l.f_pos < (l.f_input.length : Int) := by omega
    simp only [implementation, h, below, bounds, and_self, ↓reduceDIte, ↓reduceIte,
      List.getElem?_eq_getElem h.2, Option.getD_some, BitVec.toInt_ofInt, Int.bmod]
    congr 3
    omega
  · simp only [implementation, h, ↓reduceDIte]
    split <;> split <;> first | rfl | omega | (split <;> first | rfl | omega)
