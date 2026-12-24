import Model

-- A key with the value zero is not a missing key.
def Contract : Prop :=
  ∀ (m : List (List (BitVec 8) × Int)) (key : List (BitVec 8)) (fallback : Int),
    implementation m key fallback =
      match m.lookup key with
      | some v => v
      | none => fallback
