import Model

-- A fault through the second pointer must preserve the first write.
-- The third pointer observes that write exactly when it aliases the first.
def Contract : Prop :=
  ∀ a c (x y z : GoRecords.Cell), a ≠ 0 →
    implementation a 0 c x y z =
      let updated := { x with f_N := x.f_N + 1 }
      .panic (updated, y, if c = a then updated else z)
