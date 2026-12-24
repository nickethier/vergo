import Model

-- Clamp lowers n to the limit. A nil config or a nil limit means no limit.
def Contract : Prop :=
  ∀ (c : GoRecords.«ConfigPointer») (n : Int),
    (c.f_NonNil = false → implementation c n = n) ∧
    (c.f_Value.f_Limit.f_NonNil = false → implementation c n = n) ∧
    (c.f_NonNil = true → c.f_Value.f_Limit.f_NonNil = true →
      0 < c.f_Value.f_Limit.f_Value.f_Max →
        implementation c n = min n c.f_Value.f_Limit.f_Value.f_Max)
