import Contract

theorem read (xs : List (BitVec 8)) (i : Int) (h : xs ≠ []) (last : i = xs.length - 1) :
    (if 0 ≤ i ∧ i < (xs.length : Int) then Vergo.Outcome.done (xs[i.toNat]?.getD 0) else .panic) =
      .done (xs.getLast?.getD 0) := by
  have := List.length_pos_iff.mpr h
  have index : i.toNat = xs.length - 1 := by omega
  rw [if_pos (by omega), index, List.getLast?_eq_getElem?]

theorem proved : Contract := by
  intro l size
  simp only [indexLimit] at size
  by_cases h : l.f_stack = []
  · simp [implementation, Callee0.implementation, h]
  · have := List.length_pos_iff.mpr h
    have full : ¬ ((l.f_stack.length : Int) = 0) := by omega
    simp only [implementation, Callee0.implementation, full, decide_false, Bool.false_eq_true, ↓reduceIte]
    apply read _ _ h
    simp only [BitVec.toInt_ofInt, Int.bmod]
    omega
