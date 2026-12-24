import Model

-- The second pointer sees the new owner exactly when it is the same account.
def Contract : Prop :=
  ∀ a b (x y : GoRecords.Account) owner,
    implementation a b x y owner =
      let given := { x with f_owner := owner }
      if a = 0 ∨ b = 0 then (false, decide (owner = []), x, y)
      else if a = b then (true, true, given, given)
      else (true, decide (y.f_owner = owner), given, y)
