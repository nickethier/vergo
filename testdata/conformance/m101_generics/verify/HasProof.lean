import Contract

theorem proved : Contract := by
  intro s v
  simp [implementation, Option.isSome_iff_exists]
