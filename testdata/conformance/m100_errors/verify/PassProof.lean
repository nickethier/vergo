import Contract

theorem proved : Contract := by
  intro err
  simp only [implementation, Callee0.implementation]
  refine ⟨by simp, fun gone => ?_, fun kind => by simp [kind]⟩
  rcases gone with kind | ⟨kind, inside⟩
  · simp [kind]
  · have : ¬ err.f_Kind = 1 := by bv_omega
    simp only [this, kind, inside, if_true, if_false]
