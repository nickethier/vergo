import Model

def norm32 {w : Nat} (x : Vector (BitVec w) 2) : BitVec 32 :=
  BitVec.ofNat 32 (x[0] * x[0] + x[1] * x[1]).toNat

def Contract : Prop :=
  ∀ (a : Vector (BitVec 8) 2) (b : Vector (BitVec 16) 2),
    implementation a b = .done (norm32 a + norm32 b)
