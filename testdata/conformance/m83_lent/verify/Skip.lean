import Model

-- Skip never changes the data. If it returns false, it leaves the cursor alone.
def Contract : Prop :=
  ∀ (c : GoRecords.«Cursor») (n : Int),
    (implementation c n).2.f_Data = c.f_Data ∧
    ((implementation c n).1 = false → (implementation c n).2 = c)
