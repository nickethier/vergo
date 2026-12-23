import Model

-- Share reports what is left in the limiter that gave n, and tries main first.
def Contract : Prop :=
  ∀ (p : GoRecords.Pool) (n : BitVec 64),
    p.f_main.f_used ≤ p.f_main.f_max → p.f_spare.f_used ≤ p.f_spare.f_max →
    implementation p n =
      if n ≤ p.f_main.f_max - p.f_main.f_used then p.f_main.f_max - p.f_main.f_used - n
      else if n ≤ p.f_spare.f_max - p.f_spare.f_used then p.f_spare.f_max - p.f_spare.f_used - n
      else 0
