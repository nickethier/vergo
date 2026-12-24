import Model

-- The second call starts from what the first one left. The amounts are natural
-- numbers here, so 2 * n cannot wrap around.
def Contract : Prop :=
  ∀ (l : GoRecords.Limiter) (n : BitVec 64),
    l.f_used ≤ l.f_max →
    implementation l n =
      if 2 * n.toNat ≤ l.f_max.toNat - l.f_used.toNat then (n + n, true)
      else if n.toNat ≤ l.f_max.toNat - l.f_used.toNat then (n, false)
      else (0, false)
