import Model

-- Every quantity is zero after it. The names and the number of changes stay.
def Contract : Prop :=
  ∀ (items : List GoRecords.«Item») (changes : Int) (fuel : Nat), items.length < fuel → items.length < 2147483648 →
    implementation ⟨items, changes⟩ fuel = .done ⟨items.map fun item => ⟨item.f_Name, 0⟩, changes⟩
