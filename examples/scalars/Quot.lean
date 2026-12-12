import Model

-- Go integer division has a distinct failure outcome for a zero divisor.
def Contract : Prop :=
  ∀ x y : Nat, x < 2^64 → y < 2^64 →
    implementation x y = (if y = 0 then .divideByZero else .number (x / y))
