import Model

-- The result has the same rows, none is before one with more points, and rows
-- with the same points keep their order.
def Contract : Prop :=
  ∀ (rows : List GoRecords.«Row»),
    (implementation rows).Perm rows ∧
    (implementation rows).Pairwise (fun a b => b.«f_Points» ≤ a.«f_Points») ∧
    ∀ points, (implementation rows).filter (·.«f_Points» == points) = rows.filter (·.«f_Points» == points)
