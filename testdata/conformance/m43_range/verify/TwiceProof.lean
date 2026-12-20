import Contract

theorem proved : Contract := by
  refine ⟨?_, 0, 5, rfl⟩
  intro order
  unfold implementation
  repeat' split
  all_goals first | rfl | omega
