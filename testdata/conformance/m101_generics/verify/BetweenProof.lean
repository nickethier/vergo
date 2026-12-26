import Contract

theorem proved : Contract := by
  intro s
  have : Trans (α := BitVec 8) (· < ·) (· < ·) (· < ·) := ⟨BitVec.lt_trans⟩
  have order : ([97, 98] : List (BitVec 8)) < [98] := by decide
  have back : ¬ ([98] : List (BitVec 8)) < [97, 98] := by decide
  have same : ¬ ([98] : List (BitVec 8)) < [98] := by decide
  have low : ¬ ([97, 98] : List (BitVec 8)) < [97, 98] := by decide
  simp only [implementation, Callee0.implementation, Callee0.Callee0.implementation,
    Callee0.Callee1.implementation, gt_iff_lt]
  by_cases above : [98] < s
  · simp only [above, order, back, same, if_true, not_false_eq_true, true_and]
    intro _ below
    exact absurd (List.lt_trans above below) same
  · by_cases below : [97, 98] < s
    · simp only [above, below, if_true, if_false, not_false_eq_true, implies_true, and_true]
      exact fun h => low (List.lt_trans below h)
    · simp only [above, below, back, low, if_false, not_false_eq_true, true_and, false_implies]
