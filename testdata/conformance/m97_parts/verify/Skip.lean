import Model

-- If Skip returns false, it leaves the cursor in the decoder alone. It never
-- changes the data.
def Contract : Prop :=
  ∀ (d : GoRecords.«Decoder») (n : Int),
    (implementation d n).2.f_In.f_Data = d.f_In.f_Data ∧
    ((implementation d n).1 = false → (implementation d n).2.f_In = d.f_In)
