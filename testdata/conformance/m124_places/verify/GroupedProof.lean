import Contract

private theorem all : ∀ xs ∈ lists 3, implementation xs 30 =
    .done (min (ones xs) 1 + min (twos xs) 1) (max (ones xs) (twos xs)) := by
  decide +kernel

theorem proved : Contract := fun xs h => ⟨30, all xs h⟩
