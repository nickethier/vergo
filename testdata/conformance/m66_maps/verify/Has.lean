import Model

-- A set has a name exactly when one of its entries has that key.
def Contract : Prop :=
  ∀ (s : List (List (BitVec 8) × GoRecords.«Anonymous»)) (name : List (BitVec 8)),
    implementation s name = true ↔ name ∈ s.map Prod.fst
