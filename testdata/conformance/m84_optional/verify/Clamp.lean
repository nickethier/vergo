import Model

-- A bound that is nil does not matter. If low is not above high, the result is
-- n moved into the range.
def Contract : Prop :=
  ∀ (low high : GoRecords.«Int64Pointer») (n : Int),
    (low.f_NonNil = false → high.f_NonNil = false → implementation low high n = n) ∧
    (low.f_NonNil = true → (high.f_NonNil = true → low.f_Value ≤ high.f_Value) →
      low.f_Value ≤ implementation low high n) ∧
    (high.f_NonNil = true → (low.f_NonNil = true → low.f_Value ≤ high.f_Value) →
      implementation low high n ≤ high.f_Value)
