import Model

-- The number of cents, when an int64 can hold it. 0.29 is 29 cents, although
-- 0.29 * 100 is less than 29. 1.005 is 100 cents, because it is less than its
-- decimal form.
def Contract : Prop :=
  (∀ price, let cents := Vergo.Float64.add (Vergo.Float64.mul price 0x4059000000000000) 0x3fe0000000000000
    Vergo.Float64.Fits (-9223372036854775808) 9223372036854775807 cents →
      implementation price = .done (Vergo.Float64.truncate cents)) ∧
  implementation 0x3fd28f5c28f5c28f = .done 29 ∧
  implementation 0x3ff0147ae147ae14 = .done 100
