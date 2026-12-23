import Model

-- The loop needs one visit per step and one to exit.
def Contract : Prop :=
  ∀ (l n : BitVec 8) (fuel : Nat), l ≤ 10 → n.toNat < fuel →
    ∃ r, implementation l n fuel = .done r ∧ r.toNat = min 10 (l.toNat + n.toNat)
