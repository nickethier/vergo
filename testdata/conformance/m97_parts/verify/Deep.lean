import Model

-- One cursor starts at the first byte and the other at the second. Neither moves
-- the other.
def Contract : Prop :=
  ∀ (a b : BitVec 8), implementation [a, b] = .done (a, b, 2, 2)
