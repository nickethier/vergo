import Model
import Target

-- The neighbouring blocks [a, m) and [m, b) change places.
def Contract : Prop :=
  ∀ (xs : List Nat) (a m b : Nat), 2 * xs.length < Target.intLimit →
    a < m → m < b → b ≤ xs.length →
    implementation xs a m b = some
      (xs.take a ++ (xs.drop m).take (b - m) ++ (xs.drop a).take (m - a) ++ xs.drop b)
