import Model

-- Paid returns 100 for cash and the limit of a card, and panics for nil.
def Contract : Prop :=
  ∀ (p : GoRecords.«paid»),
    (p.f_Kind = 0 → implementation p = .panic) ∧
    (p.f_Kind = 1 → p.f_CardPointer.f_NonNil = true →
      implementation p = .done p.f_CardPointer.f_Value.f_Limit) ∧
    (p.f_Kind = 2 → implementation p = .done 100)
