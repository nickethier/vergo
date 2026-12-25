import Model

-- One unit of fuel more than the line has bytes is enough. The function finds a
-- setting in every line with an equals sign, and cuts the line at the first one.
def Contract : Prop :=
  ∀ (line : List (BitVec 8)) (fuel : Nat), line.length < 2147483647 → line.length < fuel →
    ∃ key value ok, implementation line fuel = .done key value ok ∧ (ok = true ↔ 61 ∈ line) ∧
      (ok = true → line = key ++ 61 :: value ∧ 61 ∉ key)
