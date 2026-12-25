import Model

-- The loop ends at its fourth visit, after one for each of the three extra
-- arguments. The sum wraps around at the size of an int.
def Contract : Prop :=
  ∀ a b : Int, implementation a b 4 = .done ((a + 2 * b - 1).bmod (2 * indexLimit).toNat)
