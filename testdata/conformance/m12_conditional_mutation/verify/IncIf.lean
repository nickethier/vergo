import Model

def Contract : Prop :=
  ∀ (c : GoRecords.Counter) (enabled : Bool),
    implementation c enabled =
      (c.f_N, if enabled then { c with f_N := c.f_N + 1 } else c)
