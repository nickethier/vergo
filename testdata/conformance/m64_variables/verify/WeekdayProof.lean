import Contract

theorem proved : Contract := by
  intro i
  split
  · rename_i h
    refine ⟨_, if_pos h, ?_⟩
    repeat' split
    all_goals decide
  · rename_i h
    exact if_neg h
