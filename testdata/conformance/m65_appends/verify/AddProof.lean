import Contract

theorem proved : Contract := by
  intro c it _ _ _ _
  first
    | rw [implementation, BitVec.toInt_ofInt_eq_self (w := 64) (by omega) (by omega) (by omega)]
    | rw [implementation, BitVec.toInt_ofInt_eq_self (w := 32) (by omega) (by omega) (by omega)]
