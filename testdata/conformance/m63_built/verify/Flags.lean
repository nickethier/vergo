import Model

-- A negative length panics. Every other one gives that many false flags.
def Contract : Prop :=
  ∀ (n : Int),
    (n < 0 → implementation n = .panic) ∧
    (0 ≤ n → implementation n = .done (List.replicate n.toNat false))
