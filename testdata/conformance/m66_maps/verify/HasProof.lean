import Contract

theorem proved : Contract := by
  intro s name
  simp only [implementation]
  induction s with
  | nil => simp
  | cons e s ih =>
    obtain ⟨k, v⟩ := e
    by_cases h : name = k
    · subst h; simp [List.lookup]
    · have h' : (name == k) = false := by simp [h]
      simp only [List.lookup, h', ih, List.map_cons, List.mem_cons, h, false_or]
