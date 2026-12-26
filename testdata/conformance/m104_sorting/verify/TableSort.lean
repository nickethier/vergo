import Model

-- The table keeps its rows and orders them by points and then by place.
def Contract : Prop :=
  ∀ (t : GoRecords.«Table»),
    (implementation t).«f_rows».Perm t.«f_rows» ∧
    (implementation t).«f_rows».Pairwise fun a b =>
      b.«f_Points» < a.«f_Points» ∨ b.«f_Points» = a.«f_Points» ∧ a.«f_Place» ≤ b.«f_Place»
