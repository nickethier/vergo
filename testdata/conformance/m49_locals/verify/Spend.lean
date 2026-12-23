import Model

-- The second call starts from what the first one left.
def Contract : Prop :=
  ∀ (balance n m : Int),
    -9223372036854775808 ≤ balance → balance < 9223372036854775808 →
    implementation balance n m =
      let left := if 0 < n ∧ n ≤ balance then balance - n else balance
      if 0 < m ∧ m ≤ left then (left - m, true) else (left, false)
