import Model

-- At cut, the window changes from values below key to values at least key.
def Contract : Prop :=
  ∀ (xs : List (BitVec 64)) (key : BitVec 64) (lo hi cut : BitVec 8),
    lo ≤ cut → cut ≤ hi → hi.toNat ≤ xs.length →
    (∀ i : Nat, lo.toNat ≤ i → i < hi.toNat →
      ((xs[i]?).getD 0 < key ↔ i < cut.toNat)) →
    ∃ visits : Nat, 0 < visits ∧ visits ≤ hi.toNat - lo.toNat + 1 ∧
      ∀ fuel, implementation xs key lo hi fuel =
        if fuel < visits then .exhausted else .done cut
