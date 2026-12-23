import Model

def Contract : Prop :=
  ∀ c : GoRecords.Cache, implementation c = true ↔ c.f_Limit ≤ c.f_Used
