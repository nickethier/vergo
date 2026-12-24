import Contract

private theorem index (s : List (BitVec 8)) :
    Callee0.Callee0.Callee0.implementation s = Vergo.indexByte s 10 :=
  by first | exact Vergo.indexByte_self s 10 | rfl -- Go 1.26 has no check before the search.

theorem proved : Contract := by
  intro s
  change decide (Callee0.Callee0.Callee0.implementation s ≥ 0) = true ↔ _
  rw [index, decide_eq_true_iff]
  rcases Vergo.indexByte_spec s 10 with ⟨none, missing⟩ | ⟨i, some, _, present, _⟩
  · rw [none]
    exact iff_of_false (by decide) missing
  · rw [some]
    exact iff_of_true (Int.natCast_nonneg i) present
