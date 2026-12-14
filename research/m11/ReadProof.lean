import Contract

theorem proved : Contract := by
  intro xs i
  unfold implementation
  by_cases h : 0 ≤ i ∧ i < xs.length
  · simp [h, show ¬ i < 0 by omega, show ¬ i ≥ xs.length by omega]
  · rw [if_neg h]
    split
    · rfl
    · rw [if_pos (by omega)]
