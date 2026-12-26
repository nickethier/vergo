import Contract

theorem proved : Contract := by
  refine ⟨?_, ?_, ?_⟩
  · intro mu k v max room
    have : ¬ (0 : Int) ≥ max := by omega
    simp [implementation, this]
  · intro mu k v max room
    have : ¬ (0 : Int) ≥ max := by omega
    simp [implementation, this]
  · intro mu made k v max full
    have : (0 : Int) ≥ max := by omega
    simp [implementation, this]
