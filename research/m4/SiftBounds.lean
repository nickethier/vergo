import Std

/- Arithmetic prototype for slices.siftDownOrdered. All variables are
   nonnegative. limit is the exclusive upper bound of the target Go int. -/
namespace SiftBounds

def left (root : Nat) := 2 * root + 1

/-- Go computes the prospective child before checking whether root is a leaf. -/
theorem prospective {limit hi root : Nat} (small : 2 * hi ≤ limit)
    (inside : root < hi) :
    2 * root < limit ∧ left root < limit ∧ root < left root := by
  unfold left
  omega

/-- Only after the left-child test does Go evaluate child + 1. -/
theorem sibling {limit n first hi root : Nat}
    (fits : n < limit) (valid : first + hi ≤ n) (active : left root < hi) :
    left root + 1 < limit ∧ first + left root < n ∧
    (left root + 1 < hi → first + left root + 1 < n) := by
  omega

/-- Either child selected by the comparator advances the root, keeps
    accesses in the window and strictly decreases the remaining distance. -/
theorem descend {limit n first hi root child : Nat}
    (fits : n < limit) (valid : first + hi ≤ n)
    (choice : child = left root ∨ child = left root + 1) (inside : child < hi) :
    first ≤ first + root ∧ first + root < first + child ∧
    first + child < first + hi ∧ first + child < limit ∧ hi - child < hi - root := by
  unfold left at choice
  omega

/-- The last heap extraction calls siftDown with an empty heap. -/
theorem empty (limit : Nat) (large : 1 < limit) :
    left 0 < limit ∧ 0 ≤ left 0 := by
  unfold left
  omega

/-- Slice length fitting an int alone cannot justify the intermediate
    multiplication. This is an arithmetic witness in the abstract model. -/
theorem width_witness :
    ∀ limit ∈ [2147483648, 9223372036854775808],
      ∃ root hi : Nat, root < hi ∧ hi < limit ∧ limit ≤ 2 * root := by
  intro limit member
  refine ⟨limit / 2, limit / 2 + 1, ?_⟩
  simp at member
  omega

end SiftBounds

#print axioms SiftBounds.prospective
#print axioms SiftBounds.sibling
#print axioms SiftBounds.descend
#print axioms SiftBounds.empty
#print axioms SiftBounds.width_witness
