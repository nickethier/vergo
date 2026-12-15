import Model

def Contract : Prop :=
  ∀ (before code : Nat) (fail : Bool),
    implementation before code fail =
      if fail then (false, 0, (before + code + 10) % 2^64, 10)
      else (false, 0, 8, 7)
