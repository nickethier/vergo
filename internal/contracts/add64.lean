import Model

def Contract : Prop :=
  ∀ x y c : BitVec 64, c.toNat ≤ 1 →
  let z := implementation x y c
  z.2.toNat ≤ 1 ∧ z.1.toNat + 2^64 * z.2.toNat = x.toNat + y.toNat + c.toNat
