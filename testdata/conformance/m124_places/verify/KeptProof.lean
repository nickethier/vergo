import Contract

private theorem all : ∀ xs ∈ lists 3, implementation xs 20 = .done (xs.filter (0 < ·)) := by
  decide +kernel

theorem proved : Contract := fun xs h => ⟨20, all xs h⟩
