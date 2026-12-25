import Contract

theorem proved : Contract := by
  intro s
  show decide (Vergo.indexText s [58, 47, 47] ≥ 0) = true ↔ _
  rw [decide_eq_true_iff]
  rcases Vergo.indexText_spec s [58, 47, 47] with ⟨none, missing⟩ | ⟨i, some, _, present, _⟩
  · rw [none]
    exact ⟨fun wrong => absurd wrong (by omega), fun found => absurd found missing⟩
  · rw [some]
    exact ⟨fun _ => present, fun _ => by omega⟩
