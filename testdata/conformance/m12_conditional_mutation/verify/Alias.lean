import Model

def Contract : Prop :=
  ∀ a b (x y : GoRecords.Counter), implementation a b x y =
    if a = 0 then .panic (x, y)
    else
      let x' := { x with f_N := x.f_N + 1 }
      if b = 0 then .panic (x', y)
      else if a = b then
        let x'' := { x' with f_N := x'.f_N + x'.f_N }
        .done (x'', x'')
      else .done ({ x' with f_N := x'.f_N + y.f_N }, y)
