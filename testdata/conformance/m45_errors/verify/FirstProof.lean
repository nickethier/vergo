import Contract

theorem proved : Contract := by
  constructor
  · rfl
  · intro x rest
    have nonempty : ¬ ((x :: rest).length : Int) = 0 := by simp only [List.length_cons]; omega
    simp only [implementation, if_neg nonempty]
    split
    · rfl
    · omega
