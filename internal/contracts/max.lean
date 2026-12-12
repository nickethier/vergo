import Model
import Target

def Contract : Prop :=
  ∀ (xs : List Nat), xs.length < Target.intLimit →
    (xs = [] ∧ implementation xs [] 0 = .panic) ∨
    (∃ m : Nat, implementation xs [] 0 = .done (Int.ofNat m) ∧
      m ∈ xs ∧ ∀ x ∈ xs, x ≤ m)
