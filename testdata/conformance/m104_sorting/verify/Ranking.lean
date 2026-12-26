import Model

-- The result has the same rows, and none is before one with more points. Nothing
-- is said about rows with the same points.
def Contract : Prop :=
  ∀ (rows : List GoRecords.«Row»),
    (implementation rows).Perm rows ∧
    (implementation rows).Pairwise fun a b => b.«f_Points» ≤ a.«f_Points»
