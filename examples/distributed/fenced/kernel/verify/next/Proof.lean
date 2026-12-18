import Contract

theorem proved : Contract := by
  intro epoch bound
  unfold implementation
  split
  · omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
