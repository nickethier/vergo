import Model

-- A negative length panics at once. A length of zero makes no progress, so no
-- amount of fuel is enough.
def Contract : Prop :=
  ∀ (s : List (BitVec 8)) (n : Int) (fuel : Nat), s ≠ [] →
    (n < 0 → implementation s n (fuel + 1) = .panic) ∧
    (n = 0 → implementation s n fuel = .exhausted)
