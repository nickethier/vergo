import Contract

private theorem all : ∀ b : BitVec 8, implementation [0, 1, b] 10 = .done (types b) (b ≠ 0) := by
  decide +kernel

theorem proved : Contract := fun b => ⟨10, all b⟩
