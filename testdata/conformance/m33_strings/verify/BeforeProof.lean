import Contract

theorem proved : Contract := by
  intro a b
  exact decide_eq_true_iff
