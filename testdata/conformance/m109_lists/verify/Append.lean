import Model

def values : GoRecords.NodePointer → List Int
  | .null => []
  | .node val next => val :: values next

-- Append gives the values of the first list, and then those of the second.
def Contract : Prop :=
  ∀ (a b : GoRecords.NodePointer) (fuel : Nat), a.nodes < fuel →
    ∃ r, implementation a b fuel = .done r ∧ values r = values a ++ values b
