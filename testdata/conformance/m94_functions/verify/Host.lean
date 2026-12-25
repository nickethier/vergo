import Model

-- The byte of "." is 46. The option sets the region, whatever it is.
def Contract : Prop :=
  ∀ name region : List (BitVec 8), implementation name region = name ++ 46 :: region
