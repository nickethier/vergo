import Contract

theorem proved : Contract := by
  intro id code names h
  refine ⟨10, ?_⟩
  simp only [lists, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.append_nil, List.not_mem_nil, or_false] at h
  repeat' rcases h with h | h
  all_goals rfl
