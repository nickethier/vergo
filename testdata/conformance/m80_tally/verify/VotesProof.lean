import Contract

theorem proved : Contract := by
  intro fuel enough
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
  rfl
