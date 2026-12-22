import Contract

theorem proved : Contract := by
  intro v w
  simp only [implementation, Callee0.implementation]
  split
  · simp_all
  · rename_i h
    have h : ¬ w.f_Major < v.f_Major := h
    simp [h]
