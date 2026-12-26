import Contract

theorem proved : Contract := by
  intro xs
  simp only [implementation, Callee0.implementation, Callee1.implementation, List.nil_append]
  refine ⟨Vergo.Sort.sort_perm _ xs, ?_⟩
  have := Vergo.Sort.sort_ordered (fun a b : Int => decide (a ≤ b)) xs
    (by simp only [decide_eq_false_iff_not, decide_eq_true_eq]; omega)
    (by simp only [decide_eq_true_eq]; omega)
  simpa only [decide_eq_true_eq] using this
