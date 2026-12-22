import Model

-- Five loop visits clear the four counters and leave the loop. The label is
-- the only field that keeps its value.
def Contract : Prop :=
  ∀ (c : GoRecords.Counter) (fuel : Nat), 5 ≤ fuel →
    implementation c fuel = .done { c with f_hits := #v[0, 0, 0, 0], f_total := 0 }
