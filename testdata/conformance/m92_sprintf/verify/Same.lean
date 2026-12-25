import Model

-- Different numbers have different texts.
def Contract : Prop :=
  ∀ a b : Int, implementation a b = decide (a = b)
