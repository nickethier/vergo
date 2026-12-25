import Contract

set_option linter.unusedSimpArgs false in
theorem proved : Contract := by
  intro a amount
  by_cases positive : Vergo.Float64.lt 0 amount <;> by_cases covered : Vergo.Float64.le amount a.f_Balance <;>
    simp [implementation, positive, covered]
