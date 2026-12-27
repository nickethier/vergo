import Contract

theorem proved : Contract := by
  intro v
  unfold implementation
  refine ⟨fun kind => ?_, fun kind => ?_, fun a b => ?_⟩
  · cases v.f_Bool <;> simp [kind]
  · simp [kind]
  · rw [if_neg a, if_neg b]
