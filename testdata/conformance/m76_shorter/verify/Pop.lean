import Model

-- An empty stack stays as it is. Otherwise the last number comes off, and the
-- others stay in their order.
def Contract : Prop :=
  implementation { f_Items := [] } = .done (0, false, { f_Items := [] }) ∧
  ∀ (items : List Int) (n : Int), items.length < 2147483647 →
    implementation { f_Items := items ++ [n] } = .done (n, true, { f_Items := items })
