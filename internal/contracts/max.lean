import Model

def Contract : Prop :=
  ∀ (xs : List Nat), xs.length < 9223372036854775808 →
    (xs = [] ∧ implementation xs [] 0 = .panic) ∨
    (∃ m : Nat, implementation xs [] 0 = .done (Int.ofNat m) ∧
      m ∈ xs ∧ ∀ x ∈ xs, x ≤ m)
