import Model

-- The list from its end to its start.
def Contract : Prop :=
  ∀ xs : List Int, implementation xs = xs.reverse
