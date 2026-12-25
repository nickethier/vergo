import Contract

theorem proved : Contract := by
  intro m
  cases m with
  | nil => rfl
  | cons e m =>
    simp only [implementation, List.map_cons, List.eraseDups_cons, List.length_cons]
    simp
