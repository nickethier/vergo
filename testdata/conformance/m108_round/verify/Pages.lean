import Model

-- For up to 40 items and pages of up to 12, the pages hold all items, and one
-- page less does not.
def Contract : Prop :=
  ∀ items < 41, ∀ size < 13, 0 < size →
    ∃ pages : Nat, implementation (items : Nat) (size : Nat) = .done (pages : Int) ∧ items ≤ pages * size ∧ pages * size < items + size
