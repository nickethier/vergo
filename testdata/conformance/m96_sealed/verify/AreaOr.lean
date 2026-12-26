import Model

-- AreaOr returns other for a nil interface, and the area of a dot is 0.
def Contract : Prop :=
  ∀ (s : GoRecords.«shape») (other : Int),
    (s.f_Kind = 0 → implementation s other = .done other) ∧
    (s.f_Kind = 1 → implementation s other = .done 0)
