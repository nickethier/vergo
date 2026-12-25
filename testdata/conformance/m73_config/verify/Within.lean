import Model

-- Within needs both pointers. A contract says nothing about Value where NonNil
-- is false.
def Contract : Prop :=
  ∀ (c : GoRecords.«ConfigPointer») (n : Int),
    implementation c n = true ↔
      c.f_NonNil = true ∧ c.f_Value.f_Limit.f_NonNil = true ∧
        n ≤ c.f_Value.f_Limit.f_Value.f_Max
