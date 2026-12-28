import Contract

private theorem all : ∀ s ∈ texts 4, implementation s 20 = .done (empty 46 s) := by
  decide +kernel

theorem proved : Contract := fun s h => ⟨20, all s h⟩
