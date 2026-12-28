import Model

-- The first n bytes, or all of them, and never an error.
def Contract : Prop :=
  ∀ (data : List (BitVec 8)) (n : BitVec 8), implementation data n = .done (data.take n.toNat, false)
