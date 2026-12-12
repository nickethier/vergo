import Proof

/- The equal-pivot branch of pdqsortOrdered. The caller must still prove
   the predecessor bound and valid indices on every path to this branch. -/
open M4.Partition (read)

theorem checked (xs : List Nat) (lo hi p : Nat)
    (fits : xs.length < Target.intLimit) (positive : 0 < lo)
    (pLo : lo ≤ p) (pHi : p < hi) (valid : hi ≤ xs.length)
    (lower : ∀ k, lo ≤ k → k < hi → read xs (lo - 1) ≤ read xs k)
    (guard : Callee0.implementation (read xs (lo - 1)) (read xs p) = false) :
    ∃ (mid : Nat) (ys : List Nat),
      interpreted xs lo hi p = some ((mid : Int), ys) ∧
      lo < mid ∧ mid ≤ hi ∧ hi - mid < hi - lo ∧
      (∀ k, lo ≤ k → k < mid → read ys k = read xs (lo - 1)) ∧
      (∀ k, mid ≤ k → k < hi → read ys (mid - 1) < read ys k) ∧
      ys.Perm xs ∧ ys.take lo = xs.take lo ∧ ys.drop hi = xs.drop hi := by
  rw [Callee0.proved] at guard
  have notLess : ¬ read xs (lo - 1) < read xs p := by simpa using guard
  have same := Nat.le_antisymm (lower p pLo pHi) (Nat.le_of_not_gt notLess)
  have minimum : ∀ k, lo ≤ k → k < hi → read xs p ≤ read xs k := by
    intro k hk bound
    rw [← same]
    exact lower k hk bound
  obtain ⟨mid, ys, output, progress, endBound, _, equal, greater, perm, pre, post⟩ :=
    Proof.proved xs lo hi p fits pLo pHi valid minimum
  refine ⟨mid, ys, ?_, progress, endBound, by omega, ?_, ?_, perm, pre, post⟩
  · rw [← validated.2.2.2]
    exact output
  · intro k left right
    exact (equal k left right).trans same.symm
  · intro k left right
    rw [equal (mid - 1) (by omega) (by omega)]
    exact greater k left right

#print axioms checked
