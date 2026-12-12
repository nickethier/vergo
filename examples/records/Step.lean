import Model

open GoRecords

def Contract : Prop :=
  ∀ (s : State) (p : Policy) (cost : BitVec 64),
    let next := implementation s p cost
    if s.f_Frozen = false ∧ p.f_Enabled = true ∧ cost ≤ p.f_Limit ∧ cost ≤ s.f_Remaining then
      next.f_Remaining = s.f_Remaining - cost ∧
      next.f_Accepted = s.f_Accepted + 1 ∧ next.f_Frozen = s.f_Frozen
    else next = s
