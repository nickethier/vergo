import Contract

theorem proved : Contract := by
  intro n
  by_cases h : 0 ≤ n ∧ n ≤ 100
  · have low : ¬ n < 0 := by omega
    have high : ¬ n > 100 := by omega
    simp only [implementation, Callee0.implementation, if_neg low, if_neg high, if_pos h]
    rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
    rfl
  · simp only [implementation, Callee0.implementation, if_neg h]
    by_cases low : n < 0
    · simp [low]
    · simp [low, show n > 100 by omega]
