import Model

-- Strict panics exactly when one of the pointers is nil.
def Contract : Prop :=
  ∀ (c : GoRecords.«ConfigPointer»),
    implementation c =
      if c.f_NonNil && c.f_Value.f_Limit.f_NonNil then
        .done c.f_Value.f_Limit.f_Value.f_Max
      else .panic
