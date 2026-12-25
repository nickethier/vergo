import Model

-- Get returns an item and no error, or nil and an error.
def Contract : Prop :=
  ∀ (s : GoRecords.ShelfPointer) (id : Int) (fuel : Nat),
    s.f_NonNil = true → s.f_Value.f_items.length < fuel → s.f_Value.f_items.length < 2147483648 →
    (∀ p ∈ s.f_Value.f_items, p.f_NonNil = true) →
    ∃ r, match s.f_Value.f_items.find? (fun p => p.f_Value.f_ID = id) with
      | some p => implementation s id fuel = .done r false ∧ r = p
      | none => implementation s id fuel = .done r true ∧ r.f_NonNil = false
