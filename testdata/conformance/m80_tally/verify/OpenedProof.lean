import Contract

theorem proved : Contract := by
  intro n fuel enough small
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have word (_ : 2 < n) : (BitVec.ofInt 64 (1 + n)).toInt = n + 1 := by
    simp only [BitVec.toInt_ofInt, Int.bmod]
    omega
  constructor
  · intro negative
    simp [implementation, entry, Callee0.implementation, negative]
  · intro large
    have positive : ¬ n < 0 := by omega
    have done : 3 < n + 1 := by omega
    simp [implementation, entry, run, step, Callee0.implementation, Callee1.implementation, positive, word large, done]
