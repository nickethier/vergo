import Model

def MidpointContract : Prop :=
  ∀ lo hi : Nat, lo ≤ hi → hi < 9223372036854775808 → midpoint lo hi = lo + (hi - lo) / 2

def Contract : Prop :=
  MidpointContract ∧
  ∀ (xs : List Nat) (key : Nat), xs.length < 9223372036854775808 → xs.Pairwise (· ≤ ·) →
    ∃ i found, implementation xs key = some (i, found) ∧ i ≤ xs.length ∧
      (∀ j : Fin xs.length, j.val < i → xs[j.val] < key) ∧
      (∀ j : Fin xs.length, i ≤ j.val → key ≤ xs[j.val]) ∧
      (found = true ↔ key ∈ xs)
