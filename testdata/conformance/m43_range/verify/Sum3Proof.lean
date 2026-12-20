import Contract

theorem proved : Contract := by
  intro a b c order
  unfold implementation
  repeat' split
  all_goals omega
