import Contract

theorem proved : Contract := by
  intro x stop extra
  have h : implementation x stop 3 =
      .done (if stop = 0 then x else if stop = 1 then x + 1 else x + 2) := by
    by_cases h0 : stop = 0
    · subst stop
      rfl
    by_cases h1 : stop = 1
    · subst stop
      rfl
    simp at h0 h1
    simp [implementation, entry, run, step, h0, h1, Ne.symm h0, Ne.symm h1, BitVec.add_assoc]
  exact (implementation_stable x stop 3 extra (by rw [h]; simp)).trans h
