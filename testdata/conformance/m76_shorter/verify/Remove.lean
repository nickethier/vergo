import Model

-- The element at i goes away and the others stay in their order. Any other i
-- panics.
def Contract : Prop :=
  ∀ (xs : List Int) (i : Int), xs.length < 2147483648 → -2147483648 ≤ i →
    implementation xs i = if 0 ≤ i ∧ i < xs.length then .done (xs.eraseIdx i.toNat) else .panic
