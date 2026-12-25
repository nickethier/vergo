import Model

-- A method that calls another in its loop. No bytes leave the struct as it was.
def Contract : Prop :=
  ∀ (t : GoRecords.«Tally») (fuel : Nat), 0 < fuel → implementation t [] fuel = .done t
