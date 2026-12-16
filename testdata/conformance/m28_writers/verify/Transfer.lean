import Model

def Contract : Prop :=
  ∀ a b (x y : GoRecords.Account) amount,
    implementation a b x y amount =
      if a = 0 then .panic (x, y)
      else
        let debited : GoRecords.Account := ⟨x.f_Balance - amount⟩
        if b = 0 then .panic (debited, y)
        else if a = b then .done (x.f_Balance, x, x)
        else .done (y.f_Balance + amount, debited, ⟨y.f_Balance + amount⟩)
