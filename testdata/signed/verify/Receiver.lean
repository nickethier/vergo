import Model

-- A successful report describes a single positive count.
def Contract : Prop := ∀ c : GoRecords.Counts,
  implementation c = true ↔
    ∃ n : Nat, c.f_Required = (n : Int) + 1 ∧
      c.f_Completed = (n : Int) + 1 ∧ c.f_Passed = (n : Int) + 1
