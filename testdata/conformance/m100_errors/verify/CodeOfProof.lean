import Contract

theorem proved : Contract := by
  intro err
  simp only [implementation, Callee0.implementation]
  refine ⟨fun kind => by simp [kind], fun kind => by simp [kind], fun kind => ?_⟩
  have : ¬ err.f_Kind = 1 := by bv_omega
  simp only [this, kind]
  cases err.f_As_Code <;> simp
