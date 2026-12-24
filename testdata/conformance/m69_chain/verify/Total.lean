import Model

-- The first page starts at zero, so it ends at its size.
def Contract : Prop :=
  ∀ (size : Int), 0 ≤ size → size < 2 ^ 63 → implementation 0 size = size
