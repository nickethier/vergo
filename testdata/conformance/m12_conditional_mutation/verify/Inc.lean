import Model

def Contract : Prop :=
  ∀ c : GoRecords.Counter,
    implementation c = (c.f_N, { c with f_N := c.f_N + 1 })
