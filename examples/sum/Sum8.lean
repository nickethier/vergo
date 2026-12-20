import Model

def prefixSum : Nat → Nat
  | 0 => 0
  | i+1 => prefixSum i + i

def Contract : Prop :=
  ∀ x0 : Nat, x0 < 256 → ∃ out, implementation x0 = some out ∧ (out = prefixSum x0 % 256)
