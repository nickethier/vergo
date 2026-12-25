import Contract

theorem proved : Contract := by
  intro name ns
  cases ns with
  | nil => rfl
  | cons n ns =>
    have h : ¬((ns.length : Int) + 1 = 0) := by omega
    have p : (0 : Int) < (ns.length : Int) + 1 := by omega
    simp [implementation, Callee0.implementation, Vergo.Outcome.bind, h, p]
