import Model

def Contract : Prop :=
  ∀ (lo hi : Nat), lo ≤ hi → hi < 9223372036854775808 →
    implementation lo hi = some (lo + (hi-lo)/2)
