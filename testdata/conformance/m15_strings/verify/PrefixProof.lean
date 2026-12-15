import Contract

theorem proved : Contract := by
  intro s p
  simp only [List.prefix_iff_eq_take, eq_comm (a := p)]
  unfold implementation
  split
  next h => rw [if_pos (by omega)]; simp
  next h =>
    have ne : s.take p.length ≠ p := by
      intro e
      have := congrArg List.length e
      rw [List.length_take] at this
      omega
    simp [ne]
