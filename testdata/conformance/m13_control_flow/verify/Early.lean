import Model

def Contract : Prop :=
  ∀ (x : BitVec 64) (stop : BitVec 8) (extra : Nat),
    implementation x stop (3 + extra) =
      .done (if stop = 0 then x else if stop = 1 then x + 1 else x + 2)
