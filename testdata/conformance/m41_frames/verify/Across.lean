import Model

def Contract : Prop :=
  ∀ (before n : Nat) (fail : Bool),
    implementation before n fail =
      if fail then
        let cell := ((before + n) * 2 + 7) % 2^64
        (false, 0, (before + 3 + cell) % 2^64, cell)
      else (false, 0, 13, 12)
