import Model

-- Named is true exactly when both names are keys of the map.
def Contract : Prop :=
  ∀ (s : GoRecords.«Set») (a b : List (BitVec 8)),
    implementation s a b = true ↔ (s.f_m.lookup a).isSome ∧ (s.f_m.lookup b).isSome
