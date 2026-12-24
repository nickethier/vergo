import Contract

theorem proved : Contract := by
  intro x lo hi
  simp only [implementation, Vergo.Float64.isNaN, Vergo.Float64.lt, Vergo.Float64.le, Vergo.Float.lt, Vergo.Float.le]
  constructor
  · intro nan
    simp [nan]
  · intro x_ok ⟨lo_ok, hi_ok, ordered⟩
    repeat' split
    all_goals simp_all <;> omega
