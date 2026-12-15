import Model

def Contract : Prop :=
  ∀ a b x y, implementation a b x y =
    (decide (a = b), x, if a = b ∧ a ≠ 0 then x else y)
