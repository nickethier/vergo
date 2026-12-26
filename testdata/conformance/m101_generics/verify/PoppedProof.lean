import Contract

theorem proved : Contract := by
  intro s
  constructor <;> intro size
  · have short : ¬ (2 < (s.length : Int)) := by omega
    simp [implementation, Callee0.implementation, Callee1.implementation, Callee2.implementation,
      Callee3.implementation, Callee4.implementation, Callee5.implementation, Vergo.Outcome.bind, short]
  · simp [implementation, Callee0.implementation, Callee1.implementation, Callee2.implementation,
      Callee3.implementation, Callee4.implementation, Callee5.implementation, Vergo.Outcome.bind, size]
