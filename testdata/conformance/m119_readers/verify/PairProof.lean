import Contract

-- The two targets need different facts.
set_option linter.unusedSimpArgs false in
theorem proved : Contract := by
  have first : (min (max 0 (-1)) 2147483647 : Int).bmod 4294967296 = 0 := by decide
  have second : (min (max 1 (-1)) 2147483647 : Int).bmod 4294967296 = 1 := by decide
  refine ⟨fun a b => ⟨⟨0⟩, ?_, rfl⟩, fun a => ⟨⟨255⟩, ?_, by decide⟩, ⟨⟨255⟩, ?_, by decide⟩⟩ <;>
    simp [implementation, Callee0.implementation, Callee1.implementation, Callee2.implementation,
      Callee2.Callee0.implementation, Vergo.Outcome.bind, first, second]
