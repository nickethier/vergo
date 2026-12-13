import Model

def Contract : Prop := ∀ (required completed passed : Int) (flag : Nat),
  ((implementation required completed passed flag).1 = true ↔
    ∃ n : Nat, required = (n : Int) + 1 ∧
      completed = (n : Int) + 1 ∧ passed = (n : Int) + 1) ∧
  ((implementation required completed passed flag).2 = false ↔ flag = 0)
