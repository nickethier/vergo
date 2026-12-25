import Model

-- A payment needs an amount above zero that the balance covers. Then the
-- balance goes down by it. Otherwise, as for a NaN, nothing changes.
def Contract : Prop :=
  ∀ (a : GoRecords.Account) (amount : BitVec 64),
    if Vergo.Float64.lt 0 amount ∧ Vergo.Float64.le amount a.f_Balance then
      implementation a amount =
        (true, { a with f_Balance := Vergo.Float64.sub a.f_Balance amount, f_Payments := a.f_Payments + 1 })
    else implementation a amount = (false, a)
