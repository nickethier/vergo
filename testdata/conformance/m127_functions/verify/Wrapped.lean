import Model

-- The limit is on the outside. The last number is the number of wrappers.
def numbers : List Int := [-20, -3, 0, 1, 7, 1000]

def Contract : Prop :=
  ∀ x ∈ numbers, ∀ limit ∈ numbers, ∀ more : Bool,
    implementation x limit more =
      .done (if more then 10 * min (2 * x + 11) limit + 3 else 10 * min (2 * x + 1) limit + 2)
