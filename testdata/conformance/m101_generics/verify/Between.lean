import Model

-- The result is never below "ab" and never above "b". A text between them stays.
def Contract : Prop :=
  ∀ (s : List (BitVec 8)),
    ¬ implementation s < [97, 98] ∧ ¬ [98] < implementation s ∧
    ([97, 98] < s → s < [98] → implementation s = s)
