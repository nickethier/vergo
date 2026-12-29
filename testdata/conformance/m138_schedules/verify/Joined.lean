import Model

-- The new list has the elements of both, for all lists that fit into memory.
def Contract : Prop :=
  ∀ a b : List Int, (a.length + b.length : Int) < indexLimit →
    implementation a b = .done (a ++ b)
