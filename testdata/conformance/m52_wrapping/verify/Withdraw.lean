import Model

-- A withdrawal takes the exact amount, or fails and changes nothing.
def Contract : Prop :=
  ∀ (a : GoRecords.Account) (n : Int), a.f_Balance < 9223372036854775808 →
    if a.f_State = 0 ∧ 0 < n ∧ n ≤ a.f_Balance then
      implementation a n = (false, { a with f_Balance := a.f_Balance - n })
    else
      implementation a n = (true, a)
