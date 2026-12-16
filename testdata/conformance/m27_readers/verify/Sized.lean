import Model

def Contract : Prop :=
  ∀ (xs : List (BitVec 8)) (x : BitVec 64) (extra : Nat),
    implementation xs x (3 + extra) =
      .done (x + BitVec.ofNat 64 xs.length + BitVec.ofNat 64 xs.length)
