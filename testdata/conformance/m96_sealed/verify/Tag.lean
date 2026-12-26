import Model

-- Tag numbers the types in the order of its cases. Its model has no panic,
-- because the cases mention every type.
def Contract : Prop :=
  ∀ (s : GoRecords.«shape»),
    s.f_Kind ≤ 4 → implementation s = s.f_Kind.toNat
