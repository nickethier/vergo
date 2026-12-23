import Model

-- The sum never wraps around, whatever the two levels are.
def Contract : Prop :=
  ∀ l by_ : Nat, l < 256 → by_ < 256 → implementation l by_ = min 10 (l + by_)
