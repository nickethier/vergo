import Model

def Contract : Prop :=
  ∀ c : GoRecords.Cache,
    (implementation c).toNat = c.f_Limit.toNat - c.f_Used.toNat
