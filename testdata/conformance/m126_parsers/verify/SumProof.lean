import Contract

-- The two targets need different facts.
set_option linter.unusedSimpArgs false in
theorem proved : Contract := by
  refine ⟨fun a b rest short => ⟨⟨0⟩, ?_, rfl⟩, fun a => ⟨⟨255⟩, ?_, by decide⟩⟩
  · have fits : ((rest.length : Int) + 1 + 1).bmod 18446744073709551616 = rest.length + 1 + 1 := by
      rw [Int.bmod_def]; omega
    have fits32 : ((rest.length : Int) + 1 + 1).bmod 4294967296 = rest.length + 1 + 1 := by
      rw [Int.bmod_def]; omega
    have after : ((rest.length : Int) + 1).bmod 18446744073709551616 = rest.length + 1 := by
      rw [Int.bmod_def]; omega
    have after32 : ((rest.length : Int) + 1).bmod 4294967296 = rest.length + 1 := by
      rw [Int.bmod_def]; omega
    have one : ¬ ((rest.length : Int) + 1 + 1 < 1) := by omega
    have one' : (1 : Int) ≤ rest.length + 1 + 1 := by omega
    have two : ¬ ((rest.length : Int) + 1 < 1) := by omega
    have two' : (2 : Int) ≤ rest.length + 1 + 1 := by omega
    simp [implementation, Callee0.implementation, Callee0.Callee0.implementation, Vergo.Outcome.bind,
      fits, fits32, after, after32, one, one', two, two']
  · simp [implementation, Callee0.implementation, Callee0.Callee0.implementation, Vergo.Outcome.bind]
