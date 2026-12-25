import Model

-- A new tag goes to the end. A tag that is there already changes nothing.
def Contract : Prop :=
  ∀ (t : GoRecords.Tags) (tag : List (BitVec 8)) (fuel : Nat),
    t.f_Value.length < fuel → t.f_Value.length < 2147483648 →
    implementation t tag fuel = .done (if tag ∈ t.f_Value then t else { f_Value := t.f_Value ++ [tag] })
