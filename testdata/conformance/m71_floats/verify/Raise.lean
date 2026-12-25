import Model

-- The limit is raised to x when x is larger. Otherwise nothing changes, which
-- includes every NaN.
def Contract : Prop :=
  ∀ (r : GoRecords.Range) (x : BitVec 64),
    if Vergo.Float64.lt r.f_High x then
      implementation r x = (true, { r with f_High := x, f_Changes := r.f_Changes + 1 })
    else implementation r x = (false, r)
