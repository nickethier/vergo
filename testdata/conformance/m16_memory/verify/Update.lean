import Model

def Contract : Prop :=
  ∀ a b (x y : GoRecords.Cell) d, implementation a b x y d =
    if a = 0 ∨ b = 0 then (false, 0, x, y)
    else if a = b then
      let z := { x with f_N := x.f_N + d + 1 }
      (true, z.f_N, z, z)
    else (false, x.f_N + d, { x with f_N := x.f_N + d }, { y with f_N := y.f_N + 1 })
