import Model

-- Find returns the pointer to the first item with the ID, or nil. It needs a list
-- without nil pointers, because it reads the ID of each item.
def Contract : Prop :=
  ∀ (items : List GoRecords.ItemPointer) (id : Int) (fuel : Nat),
    items.length < fuel → items.length < 2147483648 →
    (∀ p ∈ items, p.f_NonNil = true) →
    ∃ r, implementation items id fuel = .done r ∧
      match items.find? (fun p => p.f_Value.f_ID = id) with
      | some p => r = p
      | none => r.f_NonNil = false
