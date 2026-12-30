import Model

-- The size comes first. A size of 1 can be tried again without end.
def Contract : Prop :=
  ∀ size tries limit : Int, implementation size tries limit =
    if ¬(0 < size ∧ size ≤ limit) then [115, 105, 122, 101] -- size
    else if 5 ≤ tries ∧ size ≠ 1 then [116, 114, 105, 101, 115] -- tries
    else []
