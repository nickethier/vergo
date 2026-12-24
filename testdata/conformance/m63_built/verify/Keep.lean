import Model

-- Every item is in the result or counted, and the result keeps their order.
def Contract : Prop :=
  ∀ (items : List GoRecords.Item) (min : Int) (fuel : Nat),
    items.length < fuel → items.length < 2147483648 →
    ∃ dropped, implementation items min fuel = .done (items.filter (fun it => min ≤ it.f_N)) dropped ∧
      (items.filter (fun it => min ≤ it.f_N)).length + dropped = items.length
