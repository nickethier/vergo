import Model

-- Checked is a rule: it holds for nil and for every account and amount. The
-- bounds are what int64 allows.
def Contract : Prop :=
  ∀ a (x : GoRecords.Account) (n : Int),
    x.f_balance < 2^63 → x.f_limits.f_low < 2^63 → (implementation a x n).1 = true
