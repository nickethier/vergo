import Model

-- The unsigned word has twice as many values as nonnegative Go ints.
def Contract : Prop :=
  ∀ x : Nat, implementation x = (x + 1) % (2 * indexLimit)
