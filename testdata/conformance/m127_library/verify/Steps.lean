import Model

-- The numbers of the list, without any that is equal to the one before it. The
-- first number of each run stays, so the result starts in the same way.
def Contract : Prop :=
  ∀ xs : List Int,
    (implementation xs).Sublist xs ∧
    (∀ x, x ∈ implementation xs ↔ x ∈ xs) ∧
    (implementation xs).head? = xs.head? ∧
    ∀ (i : Nat) (h : i + 1 < (implementation xs).length),
      (implementation xs)[i]'(by omega) ≠ (implementation xs)[i + 1]
