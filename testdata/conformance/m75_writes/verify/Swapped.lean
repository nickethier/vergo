import Model

-- The two strings change places, and no index is out of range.
def Contract : Prop :=
  ∀ (a b : List (BitVec 8)), implementation a b = .done [b, a]
