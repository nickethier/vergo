import Model

def Contract : Prop :=
  ∀ (before code : Nat) (fail : Bool),
    let after := (code * 2 + before) % 2^64
    implementation before code fail =
      if fail then (true, code, 0, after) else (false, 0, code, after)
