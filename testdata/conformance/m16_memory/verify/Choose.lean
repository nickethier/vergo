import Model

def Contract : Prop :=
  ∀ a b (x y : GoRecords.Cell) first, implementation a b x y first =
    let second := if a = b ∧ a ≠ 0 then x else y
    if (if first then a else b) = 0 then .panic
    else .done ((if first then x else second).f_N, x, second)
