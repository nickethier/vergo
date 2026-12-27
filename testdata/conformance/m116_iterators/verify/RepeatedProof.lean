import Contract

private theorem all : ∀ xs ∈ lists 3, implementation xs 20 = .done (repeated xs) := by
  decide +kernel

theorem proved : Contract := fun xs h => ⟨20, all xs h⟩
