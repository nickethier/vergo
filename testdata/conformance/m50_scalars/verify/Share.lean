import Model

-- The error is non-nil exactly when there is nobody to pay. Go rounds the
-- share toward zero, as Int.tdiv does.
def Contract : Prop :=
  ∀ c n : Int, -9223372036854775808 ≤ c → c < 9223372036854775808 →
    implementation c n = .done (if n ≤ 0 then (0, true) else (Int.tdiv c n, false))
