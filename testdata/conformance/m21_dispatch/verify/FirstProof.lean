import Contract

theorem proved : Contract := by
  intro xs reverse
  match xs with
  | [] => cases reverse <;> rfl
  | [_] => cases reverse <;> rfl
  | a :: b :: rest =>
    cases reverse <;>
      simp [implementation, Callee0.implementation, Callee1.implementation,
        Vergo.Outcome.bind] <;>
      rw [if_pos (by omega), if_pos (by omega)]
