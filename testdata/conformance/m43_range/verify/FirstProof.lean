import Contract

theorem proved : Contract := by
  refine ⟨rfl, rfl, ?_⟩
  rintro ⟨key, h⟩
  have bad : false = true := (h false).trans (h true).symm
  contradiction
