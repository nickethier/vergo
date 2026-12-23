import Contract

theorem proved : Contract := by
  intro total n
  simp only [implementation]
  by_cases negative : total < 0
  · by_cases zero : n = 0 <;> simp [negative, zero, show ¬ 0 ≤ total by omega]
  · simp [negative, show 0 ≤ total by omega]
