import Model

-- Split returns two accounts, so changing one leaves the other alone.
def Contract : Prop :=
  ∀ (balance n : Int),
    -9223372036854775808 ≤ balance → balance < 9223372036854775808 →
    implementation balance n =
      if 0 < n ∧ n ≤ balance then (balance - n, 5) else (max balance 0, max balance 0)
