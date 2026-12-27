import Contract

theorem proved : Contract := by
  intro defaults settings key
  unfold implementation
  induction settings with
  | nil => rfl
  | cons entry settings ih =>
    obtain ⟨name, value⟩ := entry
    simp only [List.cons_append, List.lookup]
    split
    · rfl
    · exact ih
