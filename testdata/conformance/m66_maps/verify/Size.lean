import Model

-- The size is zero only for a map without entries, and a second entry with the
-- same key does not add to it.
def Contract : Prop :=
  (∀ m : List (Int × Bool), (implementation m).2 = decide (m = [])) ∧
  ∀ (k : Int) (a b : Bool) (m : List (Int × Bool)),
    implementation ((k, a) :: (k, b) :: m) = implementation ((k, a) :: m)
