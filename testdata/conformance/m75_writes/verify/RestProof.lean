import Contract

theorem proved : Contract := by
  intro xs n bound
  constructor
  · intro low high
    simp [implementation, low, high]
  · intro outside
    simp [implementation]
    omega
