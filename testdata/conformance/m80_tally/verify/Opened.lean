import Model

-- A negative number gives an error. A number above 2 ends the first pass.
def Contract : Prop :=
  ∀ (n : Int) (fuel : Nat), 0 < fuel → n < 2 ^ 63 - 1 →
    (n < 0 → implementation n fuel = .done 0 true) ∧
    (2 < n → implementation n fuel = .done (n + 1) false)
