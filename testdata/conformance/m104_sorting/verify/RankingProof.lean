import Contract

theorem proved : Contract := by
  intro rows
  simp only [implementation, Callee0.implementation, Callee1.implementation, List.nil_append]
  refine ⟨Vergo.Sort.unstable_perm _ _ rows, ?_⟩
  have := Vergo.Sort.unstable_ordered 3 (less := fun a b => Callee1.Callee0.implementation a b) (xs := rows)
    (by constructor <;> simp only [Callee1.Callee0.implementation, decide_eq_false_iff_not, decide_eq_true_eq] <;> omega)
  simpa only [Callee1.Callee0.implementation, decide_eq_false_iff_not, gt_iff_lt, Int.not_lt] using this
