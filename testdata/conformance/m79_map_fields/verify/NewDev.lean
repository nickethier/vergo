import Model

-- The second entry of the literal wins if it has the same key.
def Contract : Prop :=
  ∀ (name env : List (BitVec 8)), implementation name env = decide (env = [101, 110, 118])
