import Model

-- Matching counts are represented by the successor of a natural number.
def Contract : Prop := ∀ (required completed passed : Int),
  implementation required completed passed = true ↔
    ∃ n : Nat, required = (n : Int) + 1 ∧
      completed = (n : Int) + 1 ∧ passed = (n : Int) + 1
