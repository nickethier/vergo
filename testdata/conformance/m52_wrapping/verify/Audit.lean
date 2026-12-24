import Model

def Contract : Prop :=
  ∀ a : GoRecords.Account, implementation a = true ↔ a.f_Balance < 0
