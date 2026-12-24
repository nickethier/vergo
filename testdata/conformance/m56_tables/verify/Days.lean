import Model

-- A month outside the table panics. Every month in it has 28 to 31 days.
def Contract : Prop :=
  ∀ month : Int,
    if 0 ≤ month ∧ month < 12 then
      ∃ days, implementation month = .done days ∧ 28 ≤ days ∧ days ≤ 31
    else implementation month = .panic
