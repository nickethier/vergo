import Model

-- Smallest returns one of the pointers, and no number in the list is below it. It
-- returns nil only if every pointer is nil.
def Contract : Prop :=
  ∀ (ps : List GoRecords.«Int64Pointer») (fuel : Nat),
    ps.length < fuel → ps.length < 2147483648 →
    ∃ r, implementation ps fuel = .done r ∧
      (r.f_NonNil = true → r ∈ ps) ∧
      ∀ p ∈ ps, p.f_NonNil = true → r.f_NonNil = true ∧ r.f_Value ≤ p.f_Value
