import Model

-- The result is what follows the first n elements. Any other n panics.
def Contract : Prop :=
  ∀ (xs : List Int) (n : Int), xs.length < 2147483648 →
    (0 ≤ n → n ≤ xs.length → implementation xs n = .done (xs.drop n.toNat)) ∧
    (n < 0 ∨ xs.length < n → implementation xs n = .panic)
