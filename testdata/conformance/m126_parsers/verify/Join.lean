import Model

-- Each text comes after the low byte of its length.
def Contract : Prop :=
  ∀ (a b : List (BitVec 8)), implementation a b =
    BitVec.ofNat 8 a.length :: a ++ BitVec.ofNat 8 b.length :: b
