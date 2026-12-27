import Model

-- A key has the value from the settings if there is one, and otherwise the
-- value from the defaults.
def Contract : Prop :=
  ∀ (defaults settings : List (List (BitVec 8) × List (BitVec 8))) (key : List (BitVec 8)),
    (implementation defaults settings).lookup key =
      match settings.lookup key with
      | some value => some value
      | none => defaults.lookup key
