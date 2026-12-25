import Contract

theorem proved : Contract := by
  constructor
  · intro a b rest
    have first : (0 : Int) < rest.length + 1 + 1 := by omega
    have second : (1 : Int) < rest.length + 1 + 1 := by omega
    simp [implementation, Callee0.implementation, Callee0.Callee0.implementation,
      Vergo.Outcome.bind, first, second]
  · intro data short
    match data, short with
    | [], _ => rfl
    | [_], _ => rfl
