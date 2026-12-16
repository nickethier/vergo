import Model

def Contract : Prop :=
  ∀ m : GoRecords.Meter, implementation m = m.f_Counters.f_Pair.f_Count
