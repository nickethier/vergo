import Model

-- The result has the same numbers, and none is before a smaller one.
def Contract : Prop :=
  ∀ (xs : List Int), (implementation xs).Perm xs ∧ (implementation xs).Pairwise (· ≤ ·)
