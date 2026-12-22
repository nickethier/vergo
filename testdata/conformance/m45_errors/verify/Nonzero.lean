import Model

-- The result is true, a non-nil error, exactly when some element is zero.
def Contract : Prop :=
  ∀ xs : List (BitVec 64), (xs.length : Int) < indexLimit →
    implementation xs (xs.length + 1) = .done (decide (0 ∈ xs))
