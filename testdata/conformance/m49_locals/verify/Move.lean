import Model

-- A move takes n from one struct and adds it to the other. The second result
-- also counts the slot that Mark changed.
def Contract : Prop :=
  ∀ (source target : GoRecords.Account) (n : Int),
    source.f_balance < 9223372036854775808 → -9223372036854775808 ≤ target.f_balance →
    0 < n → n ≤ source.f_balance → target.f_balance + n + 65535 < 9223372036854775808 →
    implementation source target n =
      .done (source.f_balance - n, target.f_balance + n + (target.f_used[0] + 1).toNat)
