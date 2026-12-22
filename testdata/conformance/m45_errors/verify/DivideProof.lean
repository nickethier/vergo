import Contract

theorem proved : Contract := by
  intro x y
  by_cases h : y = 0
  · exact ⟨0, true, by simp [implementation, h], by simp [h], by simp⟩
  · exact ⟨x / y, false, by simp [implementation, h], by simp [h], by simp⟩
