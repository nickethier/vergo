import Model

def Has : GoRecords.TreePointer → Int → Prop
  | .null, _ => False
  | .node key left right, x => x = key ∨ Has left x ∨ Has right x

-- The new tree has the key, all keys of the old tree and no others.
def Contract : Prop :=
  ∀ (t : GoRecords.TreePointer) (key : Int) (fuel : Nat), t.nodes < fuel →
    ∃ r, implementation t key fuel = .done r ∧ ∀ x, Has r x ↔ x = key ∨ Has t x
