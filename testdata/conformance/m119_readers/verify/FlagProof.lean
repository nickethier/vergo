import Contract

-- The two targets need different facts.
set_option linter.unusedSimpArgs false in
theorem proved : Contract := by
  constructor
  · decide
  · intro b rest
    have more : ¬ ((rest.length : Int) + 1 ≤ 0) := by omega
    have inside : (0 : Int) < rest.length + 1 := by omega
    have first : (min (max 0 (-1)) 2147483647 : Int).bmod 4294967296 = 0 := by decide
    simp [implementation, Callee0.implementation, Callee1.implementation, Callee1.Callee0.implementation,
      Vergo.Outcome.bind, more, inside, first, bne]
    try rfl
