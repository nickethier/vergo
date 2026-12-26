import Contract

theorem proved : Contract := by
  refine ⟨fun n h => ?_, by decide, by decide, by decide, by decide, fun n h => ?_⟩
  · simp [implementation, Callee0.implementation, Callee1.implementation, Callee1.Callee0.implementation,
      Callee2.implementation, Callee3.implementation, h]
  · have : ¬ n < 0 ∧ ¬ n = 0 ∧ ¬ n = 1 ∧ ¬ n = 2 ∧ ¬ n = 3 ∧ ¬ n = 4 ∨ n = 4 := by omega
    rcases this with ⟨a, b, c, d, e, f⟩ | rfl
    · simp [implementation, Callee0.implementation, Callee1.implementation, Callee1.Callee0.implementation,
        Callee2.implementation, Callee3.implementation, a, b, c, d, e, f]
    · decide
