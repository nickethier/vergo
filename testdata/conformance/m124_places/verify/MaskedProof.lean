import Contract

private theorem all : ∀ s ∈ texts 3, implementation s 30 = .done (42 :: s.dropWhile (· != 46)) := by
  decide +kernel

theorem proved : Contract := fun s h => ⟨30, all s h⟩
