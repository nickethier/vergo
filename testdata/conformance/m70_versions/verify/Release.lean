import Model

def Digits (s : List (BitVec 8)) : Prop := s ≠ [] ∧ ∀ c ∈ s, 48 ≤ c ∧ c ≤ 57

-- With one unit of fuel more than the string has bytes, both searches end. If
-- the result is ok, the string is two numbers with a dot between them.
def Contract : Prop :=
  ∀ (v : List (BitVec 8)) (fuel : Nat), v.length < 2147483648 → v.length < fuel →
    ∃ major minor ok, implementation v fuel = .done major minor ok ∧
      (ok = true → v = major ++ 46 :: minor ∧ Digits major ∧ Digits minor)
