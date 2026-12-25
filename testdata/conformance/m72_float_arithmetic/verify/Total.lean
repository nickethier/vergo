import Model

-- The elements are added from left to right, starting with 0.
def Contract : Prop :=
  ∀ (xs : List (BitVec 64)) (fuel : Nat), xs.length < 2 ^ 31 → xs.length < fuel →
    implementation xs fuel = .done (xs.foldl Vergo.Float64.add 0)
