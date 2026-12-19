import Model

def Contract : Prop :=
  ∀ (a b step : BitVec 64),
    let left := if a < step then a + step else a - step
    let right := if b < step then b + step else b - step
    implementation a b step = (left, right + 1, left + 1)
