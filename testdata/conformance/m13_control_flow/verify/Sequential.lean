import Model

-- The second loop doubles the result of the first when b is odd.
def Contract : Prop :=
  ∀ (x a b : BitVec 8) (extra : Nat),
    let y := if a &&& 1 = 1 then x + 3 else x
    implementation x a b (4 + extra) = .done (if b &&& 1 = 1 then y * 2 else y)
