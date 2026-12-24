import Model

-- The count is at most the length of the string, and zero only for a string of
-- spaces. One unit of fuel more than the string has bytes is enough.
def Contract : Prop :=
  ∀ (s : List (BitVec 8)) (fuel : Nat), s.length < 2147483648 → s.length < fuel →
    ∃ n : Int, implementation s fuel = .done n ∧ 0 ≤ n ∧ n ≤ s.length ∧ (n = 0 ↔ ∀ c ∈ s, c = 32)
