import Contract

-- The two targets need different facts.
set_option linter.unusedSimpArgs false in
theorem proved : Contract := by
  intro data n
  have small : n.toNat < 256 := n.isLt
  have fits : (n.toNat : Int).bmod 18446744073709551616 = n.toNat := by rw [Int.bmod_def]; omega
  have first : (min (max 0 (-1)) 2147483648 : Int).bmod 4294967296 = 0 := by decide
  have last : (min (max (n.toNat : Int) (-1)) 2147483648 : Int).bmod 4294967296 = n.toNat := by
    rw [Int.bmod_def]; omega
  by_cases none : n.toNat = 0
  · simp [implementation, Callee0.implementation, Callee1.implementation, Callee2.implementation,
      Callee2.Callee0.implementation, Vergo.Outcome.bind, fits, none]
  by_cases empty : data = []
  · simp [implementation, Callee0.implementation, Callee1.implementation, Callee2.implementation,
      Callee2.Callee0.implementation, Vergo.Outcome.bind, fits, none, empty]
  by_cases part : n.toNat < data.length
  · have within : n.toNat ≤ data.length := by omega
    simp [implementation, Callee0.implementation, Callee1.implementation, Callee2.implementation,
      Callee2.Callee0.implementation, Vergo.Outcome.bind, fits, first, last, none, empty, part, within]
  · simp [implementation, Callee0.implementation, Callee1.implementation, Callee2.implementation,
      Callee2.Callee0.implementation, Vergo.Outcome.bind, fits, first, last, none, empty, part]
    rw [List.take_of_length_le (by omega)]
