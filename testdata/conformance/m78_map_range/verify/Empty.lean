import Model

-- A map is empty exactly if it has no entries. The loop never gets to a second.
def Contract : Prop :=
  ∀ m : List (List (BitVec 8) × Bool), implementation m = decide (m = [])
