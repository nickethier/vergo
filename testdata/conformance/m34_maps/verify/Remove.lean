import Model

def Contract : Prop :=
  ∀ a b reset, implementation a b reset = (0, !reset && decide (a ≠ b))
