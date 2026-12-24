import Model

-- The table marks groups 1, 5 and 7 of 32 values each.
def Contract : Prop :=
  ∀ x : Nat, x < 256 → (implementation x = true ↔ x / 32 = 1 ∨ x / 32 = 5 ∨ x / 32 = 7)
