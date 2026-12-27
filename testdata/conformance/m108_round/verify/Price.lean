import Model

-- Up to 5, an amount that is already in whole cents stays the same. 19.999 is
-- 20, and -0.005 is -0.01. 1.005 is 1, because it is less than its decimal form.
def Contract : Prop :=
  (∀ cents < 501, let amount := Vergo.Float64.div (Vergo.Float64.ofInt (cents : Nat)) 0x4059000000000000
    implementation amount = amount) ∧
  implementation 0x4033ffbe76c8b439 = 0x4034000000000000 ∧
  implementation 0xbf747ae147ae147b = 0xbf847ae147ae147b ∧
  implementation 0x3ff0147ae147ae14 = 0x3ff0000000000000
