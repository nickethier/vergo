import Model

-- Dev is on exactly when DEV is "1". The port is PORT if the map has that key,
-- even with an empty value, and "8080" otherwise.
def Contract : Prop :=
  ∀ env : List (List (BitVec 8) × List (BitVec 8)),
    (implementation env).f_Dev = decide (env.lookup [68, 69, 86] = some [49]) ∧
    (implementation env).f_Port = (env.lookup [80, 79, 82, 84]).getD [56, 48, 56, 48]
