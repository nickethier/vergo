import Contract

theorem proved : Contract := by
  intro xs i
  split
  next h =>
    simp only [implementation, if_pos h]
    refine ⟨_, rfl, by simp, ?_⟩
    intro k
    by_cases e : k = i.toNat
    · subst k
      simp [show i.toNat < xs.length by omega]
    · simp [e, Ne.symm e]
  next h => simp [implementation, h]
