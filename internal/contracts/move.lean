import Model

-- The acceptance condition and conservation law use mathematical addition.
def Contract : Prop :=
  ∀ (p : Pool) (n : Nat),
    p.a < 2^64 → p.b < 2^64 → n < 2^64 →
    let result := implementation p n
    result = (if n ≤ p.a ∧ p.b + n < 2^64 then (⟨p.a - n, p.b + n⟩, true)
              else (p, false)) ∧
    result.1.a < 2^64 ∧ result.1.b < 2^64 ∧
    result.1.a + result.1.b = p.a + p.b
