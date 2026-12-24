import Model

-- A zero divisor panics in the first call. Any divisor above one ends the loop.
def Contract : Prop :=
  (∀ (n : BitVec 16) (fuel : Nat), n ≠ 0 → implementation n 0 (fuel + 1) = .panic) ∧
  (∀ (n d : BitVec 16) (fuel : Nat), 1 < d → n.toNat < fuel → ∃ count, implementation n d fuel = .done count)
