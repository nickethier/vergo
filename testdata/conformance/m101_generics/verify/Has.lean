import Model

-- Has is true exactly when the map has the key.
def Contract : Prop :=
  ∀ (s : GoRecords.«Set») (v : List (BitVec 8)),
    implementation s v = true ↔ ∃ x, s.f_m.lookup v = some x
