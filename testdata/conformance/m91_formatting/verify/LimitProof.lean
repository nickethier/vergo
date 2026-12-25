import Contract

theorem proved : Contract := by
  intro n
  unfold implementation
  repeat' split
  all_goals first | rfl | omega
