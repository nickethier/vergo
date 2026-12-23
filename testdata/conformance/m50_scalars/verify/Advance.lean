import Model

-- The result says whether the state changed. The tries never do.
def Contract : Prop :=
  ∀ j : GoRecords.Job,
    if j.f_State = 0 then implementation j = (true, { j with f_State := 1 })
    else if j.f_State = 1 then implementation j = (true, { j with f_State := 2 })
    else implementation j = (false, j)
