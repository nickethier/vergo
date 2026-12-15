import Model

def Contract : Prop :=
  ∀ a b (x y : GoRecords.Cell), implementation a b x y =
    if a = 0 ∨ b = 0 then .panic
    else if a = b then .done (x, x)
    else .done ({ x with f_N := y.f_N }, y)
