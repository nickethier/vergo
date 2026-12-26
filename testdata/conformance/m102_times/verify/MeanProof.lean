import Contract

theorem proved : Contract := by
  refine ⟨fun sum => rfl, fun count some => ?_, by decide⟩
  exact ⟨_, _, by simp only [implementation, ne_eq, some, not_false_eq_true, if_true]; rfl, rfl⟩
