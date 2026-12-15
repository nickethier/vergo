import Model

def Contract : Prop :=
  ∀ (x : Nat) (y : BitVec 16),
    implementation x y = BitVec.ofNat 16 ((x + x) % 256) + (y + y)
