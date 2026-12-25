import Model

-- Only the number on top changes.
def Contract : Prop :=
  ∀ (items : List Int) (old n : Int), items.length < 2147483647 →
    implementation { f_Items := items ++ [old] } n = .done ({ f_Items := items ++ [n] }, old)
