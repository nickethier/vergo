import Model

-- A successful report describes a single positive count and no failures.
def Contract : Prop := ∀ c : GoRecords.verificationCounts,
  implementation c = true ↔
    ∃ n : Nat, c.f_Required = (n : Int) + 1 ∧
      c.f_Completed = (n : Int) + 1 ∧ c.f_Passed = (n : Int) + 1 ∧ c.f_Failed = 0
