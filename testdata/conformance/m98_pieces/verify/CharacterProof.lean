import Contract

theorem proved : Contract := by
  intro r
  constructor
  · intro low high
    simp [implementation, Callee0.implementation, Callee0.Callee0.implementation, low, high]
  · intro bad
    rcases bad with bad | bad | bad <;>
      simp (disch := omega) only [implementation, Callee0.implementation, Callee0.Callee0.implementation,
        if_pos, if_neg] <;> rfl
