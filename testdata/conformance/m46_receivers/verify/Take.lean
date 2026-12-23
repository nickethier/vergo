import Model

-- Only the modeled fields appear here. The skipped ones are listed in the
-- assumptions of the verification report.
def Contract : Prop :=
  ∀ (c : GoRecords.Cache) (n : BitVec 64),
    if c.f_Used.toNat + n.toNat ≤ c.f_Limit.toNat then
      implementation c n =
        (true, { c with f_Used := c.f_Used + n, f_Stats := { c.f_Stats with f_Hits := c.f_Stats.f_Hits + 1 } })
    else
      implementation c n =
        (false, { c with f_Stats := { c.f_Stats with f_Misses := c.f_Stats.f_Misses + 1 } })
