import Model
import Target

-- pdqsortOrdered needs an in-range pivot and a valid hint tag, not a
-- pivot-quality or sortedness guarantee. The slice is read-only in the
-- verified model; xs is not a writable parameter.
def Contract : Prop :=
  ∀ (xs : List Nat) (lo hi : Nat), xs.length < Target.intLimit →
    lo < hi → hi ≤ xs.length →
    ∃ pivot hint, implementation xs lo hi = some (pivot, hint) ∧
      (lo : Int) ≤ pivot ∧ pivot < hi ∧ (hint = 0 ∨ hint = 1 ∨ hint = 2)
