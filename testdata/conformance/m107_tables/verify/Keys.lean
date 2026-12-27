import Model

-- The result has the keys of the map and nothing else, each once and in order.
def Contract : Prop :=
  ∀ m : List (List (BitVec 8) × Int),
    (∀ key, key ∈ implementation m ↔ ∃ n, m.lookup key = some n) ∧
      (implementation m).Pairwise fun a b => a ≤ b ∧ a ≠ b
