import Model

-- The byte of ":" is 58. Two keys are the same exactly when their names are, if
-- the tenants have no colon.
def Contract : Prop :=
  (∀ tenant name : List (BitVec 8), implementation tenant name = tenant ++ 58 :: name) ∧
  ∀ a b c d : List (BitVec 8), 58 ∉ a → 58 ∉ c → implementation a b = implementation c d → a = c ∧ b = d
