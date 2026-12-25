import Model

-- The result is false if any element that Go can look up is not positive. The
-- bound is the largest int on linux/386.
def Contract : Prop :=
  ∀ (m : List (Int × Int)) (k n : Int), m.length < 2 ^ 31 → m.lookup k = some n → n ≤ 0 →
    ∀ fuel, implementation m fuel ≠ .done true
