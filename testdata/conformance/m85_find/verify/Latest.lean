import Model

-- Latest points to a tag of the list that no other tag comes after. It returns nil
-- only for an empty list.
def Contract : Prop :=
  ∀ (tags : List GoRecords.Tag) (fuel : Nat),
    tags.length < fuel → tags.length < 2147483648 →
    ∃ r, implementation tags fuel = .done r ∧
      (r.f_NonNil = true → r.f_Value ∈ tags) ∧
      ∀ t ∈ tags, r.f_NonNil = true ∧ t.f_Order ≤ r.f_Value.f_Order
