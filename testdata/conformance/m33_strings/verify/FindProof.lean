import Contract

theorem proved : Contract := by
  intro xs target budget
  suffices ∀ i, run xs target budget i =
      match search xs target budget i with
      | none => .exhausted
      | some j => .done j from this 0
  induction budget with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    rw [run, step, search]
    by_cases h : i < (xs.length : Int)
    · rw [if_pos h, if_neg (show ¬ i ≥ (xs.length : Int) by omega)]
      by_cases matchesRune : Vergo.runeAt xs i = target <;> simp only [matchesRune, ↓reduceIte]
      exact ih _
    · rw [if_neg h, if_pos (show i ≥ (xs.length : Int) by omega)]
