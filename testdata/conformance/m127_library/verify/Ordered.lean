import Model

-- The result has the same numbers. The bits of each number are kept, also of -0
-- and of numbers that are NaN.
def Contract : Prop :=
  ∀ xs : List (BitVec 64), (implementation xs).Perm xs
