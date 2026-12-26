import Model

-- Only the quantity of item i and the number of changes are different after it.
-- The quantity is not negative.
def Contract : Prop :=
  ∀ (items : List GoRecords.«Item») (changes i qty : Int), 0 ≤ changes → changes < 2147483647 →
    implementation ⟨items, changes⟩ i qty = if 0 ≤ i ∧ i < items.length
      then .done ⟨items.set i.toNat ⟨((items[i.toNat]?).getD ⟨[], 0⟩).f_Name, max qty 0⟩, changes + 1⟩
      else .panic
