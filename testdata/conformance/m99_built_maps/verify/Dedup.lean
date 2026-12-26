import Model

-- No string occurs twice in the result, and it has the same strings as xs.
def Contract : Prop :=
  ∀ (xs : List (List (BitVec 8))) (fuel : Nat), xs.length < fuel → xs.length < 2147483648 →
    ∃ out, implementation xs fuel = .done out ∧ out.Nodup ∧ ∀ x, x ∈ out ↔ x ∈ xs
