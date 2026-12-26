import Model

-- The entry is gone, and every other one stays. A nil map stays nil.
def Contract : Prop :=
  ∀ (c : GoRecords.«Cache») (k : List (BitVec 8)),
    (∀ v, (k, v) ∉ (implementation c k).f_items.f_Entries) ∧
    (∀ e ∈ c.f_items.f_Entries, e.1 ≠ k → e ∈ (implementation c k).f_items.f_Entries) ∧
    (implementation c k).f_items.f_Made = c.f_items.f_Made
