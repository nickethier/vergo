import Contract

theorem proved : Contract := by
  intro c k
  refine ⟨?_, ?_, rfl⟩
  · intro v found
    simp [implementation] at found
  · intro e there other
    simp [implementation, there, other]
