import Model

-- The map has the names that came after the last empty one and did not leave.
def Contract : Prop :=
  ∀ (came left : List (List (BitVec 8))) (fuel : Nat), came.length + left.length + 1 < fuel →
    came.length < 2147483648 → left.length < 2147483648 →
    ∃ m, implementation came left fuel = .done m ∧
      ∀ x, m.lookup x = if x ∈ came.reverse.takeWhile (· ≠ []) ∧ x ∉ left then some true else none
