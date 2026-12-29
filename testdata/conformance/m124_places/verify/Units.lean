import Model

-- The method changes the units, sets the limit and adds one note.
def Contract : Prop :=
  ∀ units limit : Int, implementation units limit =
    if units ≤ 0 then (0, false) else (min units (max limit 1), true)
