import Model

-- The second call sees what the first call and the store between them wrote.
def Contract : Prop :=
  ∀ (c : GoRecords.Counter) (i : Int) (n : BitVec 16),
    -indexLimit ≤ c.f_total → c.f_total + 12 < indexLimit →
    implementation c i n =
      if h : 0 ≤ i ∧ i.toNat < 4 then
        let last := c.f_hits[i.toNat] + n + n
        .done (last, { c with f_hits := c.f_hits.set i.toNat last, f_total := c.f_total + 12 })
      else .panic
