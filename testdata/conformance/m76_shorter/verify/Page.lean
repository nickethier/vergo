import Model

-- A page never panics, also when offset + limit does not fit an int. It is
-- empty for a negative offset or limit.
def Contract : Prop :=
  ∀ (items : List (List (BitVec 8))) (offset limit : Int),
    items.length < 2147483648 → offset < 2147483648 →
    implementation items offset limit =
      .done (if 0 ≤ offset ∧ 0 ≤ limit then (items.drop offset.toNat).take limit.toNat else [])
