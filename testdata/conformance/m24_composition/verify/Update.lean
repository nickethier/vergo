import Model

def Contract : Prop :=
  ∀ a b (x y : GoRecords.Cell) enabled,
    implementation a b x y enabled =
      if a = 0 ∨ b = 0 then (0, x, y)
      else
        let left := if enabled then { x with f_N := x.f_N + 1 } else x
        let right := if a = b then left else y
        (right.f_N + 1, left, right)
