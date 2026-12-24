import Model

-- Default returns the limit of the config, or a new one.
def Contract : Prop :=
  ∀ (c : GoRecords.«ConfigPointer») (n : Int),
    (implementation c n).f_NonNil = true ∧
    (c.f_NonNil = false → (implementation c n).f_Value.f_Max = n) ∧
    (c.f_NonNil = true → c.f_Value.f_Limit.f_NonNil = true →
      implementation c n = c.f_Value.f_Limit)
