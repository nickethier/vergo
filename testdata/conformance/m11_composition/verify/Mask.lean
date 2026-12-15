import Model

-- Exactly the bits shared with the mask are removed.
def Contract : Prop :=
  ∀ x m : BitVec 16, implementation x m = x ^^^ (x &&& m)
