import Contract

theorem proved : Contract := by
  intro fuel
  constructor
  · change run true fuel false = .exhausted
    induction fuel with
    | zero => rfl
    | succ f ih => exact ih
  · rfl
