import Model

-- Only a hard limit that the map has can refuse n.
def Contract : Prop :=
  ∀ (c : GoRecords.«Config») (name : List (BitVec 8)) (n : Int),
    implementation c name n = true ↔ ∀ l, c.f_Limits.lookup name = some l → l.f_Hard = true → n ≤ l.f_Max
