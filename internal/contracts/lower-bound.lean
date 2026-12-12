import Model
import Target

def Contract : Prop :=
  ∀ (xs : List Nat) (key : Nat), xs.length < Target.intLimit → xs.Pairwise (· ≤ ·) →
    ∃ i, implementation xs key = some i ∧ i ≤ xs.length ∧
      (∀ j : Fin xs.length, j.val < i → xs[j.val] < key) ∧
      (∀ j : Fin xs.length, i ≤ j.val → key ≤ xs[j.val])

def LowerBoundSpec : Prop := Contract
