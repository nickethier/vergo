import Contract

theorem proved : Contract := by
  intro xs i d
  split
  next h =>
    have hi : i.toNat < xs.length := by omega
    simp only [implementation, if_pos h]
    refine ⟨_, _, rfl, by simp [hi], by simp, ?_⟩
    intro k
    by_cases e : k = i.toNat
    · subst k
      rw [if_pos rfl]
      exact List.getElem?_set_self hi
    · simp [e, Ne.symm e]
  next h => simp [implementation, h]
