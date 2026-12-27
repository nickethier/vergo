import Contract

-- The two targets need different facts.
set_option linter.unusedSimpArgs false in
theorem proved : Contract := by
  constructor
  · decide
  · intro kind text short
    have more : ¬ ((text.length : Int) + 1 ≤ 0) := by omega
    have inside : (0 : Int) < text.length + 1 := by omega
    have within : (1 : Int) ≤ text.length + 1 := by omega
    have first : (min (max 0 (-1)) 2147483647 : Int).bmod 4294967296 = 0 := by decide
    have second : (min (max 1 (-1)) 2147483648 : Int).bmod 4294967296 = 1 := by decide
    simp [implementation, Callee0.implementation, Callee1.implementation, Callee1.Callee0.implementation,
      Callee1.Callee1.implementation, Vergo.Outcome.bind, more, inside, within, first, second]
    cases text with
    | nil => simp
    | cons b rest =>
      have left : (1 : Int) < (b :: rest).length + 1 := by simp; omega
      simp only [left, if_true]
