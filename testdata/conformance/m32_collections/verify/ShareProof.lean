import Contract

theorem proved : Contract := by
  intro s i v
  split
  next h =>
    have hi : i.toNat < s.length := by omega
    simp [implementation, h, hi]
  next h => simp [implementation, h]
