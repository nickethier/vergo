import Model

-- An open account can give what it holds above its lower limit. With one
-- account behind both pointers, the balance ends where it started.
def Contract : Prop :=
  ∀ a b (x y : GoRecords.Account) (n : Int),
    a ≠ 0 → b ≠ 0 → x.f_closed = false →
    0 ≤ x.f_limits.f_low → 0 < n → n ≤ x.f_balance - x.f_limits.f_low →
    x.f_balance < 2^63 → 0 ≤ y.f_balance → y.f_balance + n < 2^63 →
    let (ok, _, x', y') := implementation a b x y n
    ok = true ∧
      if a = b then x' = y' ∧ x'.f_balance = x.f_balance
      else x'.f_balance = x.f_balance - n ∧ y'.f_balance = y.f_balance + n
