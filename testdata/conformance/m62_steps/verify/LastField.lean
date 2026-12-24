import Model

-- The result is the end of the string from its last comma on, and a string that
-- has none is the whole result.
def Contract : Prop :=
  ∀ (s : List (BitVec 8)) (fuel : Nat), s.length < 2147483648 → s.length < fuel →
    ∃ before last, implementation s fuel = .done last ∧ 44 ∉ last ∧
      s = before ++ last ∧ (before = [] ∨ before.getLast? = some 44)
