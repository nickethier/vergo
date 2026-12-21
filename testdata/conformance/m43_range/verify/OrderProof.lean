import Contract

theorem proved : Contract := by
  refine ⟨?_, ?_, ?_⟩
  · intro order
    unfold implementation
    repeat' split
    all_goals decide
  · intro seq h
    simp only [orders, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
  · rintro ⟨key, h⟩
    exact absurd ((h 0).trans (h 5).symm) (by decide)
