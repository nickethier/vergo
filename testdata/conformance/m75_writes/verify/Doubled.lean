import Model

-- The result holds twice each element in their order. The bounds on the
-- elements exclude overflow. No index is out of range.
def Contract : Prop :=
  ∀ (xs : List Int) (fuel : Nat), xs.length < fuel → xs.length < 2147483648 →
    (∀ x ∈ xs, -1073741824 ≤ x ∧ x < 1073741824) →
    implementation xs fuel = .done (xs.map (2 * ·))
