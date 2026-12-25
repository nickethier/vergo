import Model

-- The buffer keeps its contents, followed by s between quotes.
def Contract : Prop :=
  ∀ (dst s : List (BitVec 8)), implementation dst s = dst ++ [34#8] ++ s ++ [34#8]
