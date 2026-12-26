import Contract

theorem proved : Contract := by
  intro d
  constructor
  · intro done
    simp [implementation, Callee0.implementation, Vergo.Outcome.bind, done]
  · intro b rest start count
    have more : ¬ ((rest.length : Int) + 1 ≤ 0) := by omega
    have inside : (0 : Int) < rest.length + 1 := by omega
    simp [implementation, Callee0.implementation, Vergo.Outcome.bind, start, count, more, inside]
