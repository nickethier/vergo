import Proof

open M4.Partition (read)

/-- A window inherits its predecessor bound through any framed permutation.
    At the beginning of the slice the bound is vacuous. -/
def Bounded (xs : List Nat) (lo hi : Nat) : Prop :=
  0 < lo → ∀ k, lo ≤ k → k < hi → read xs (lo - 1) ≤ read xs k

private theorem windowPerm {xs ys : List Nat} {lo hi : Nat}
    (ordered : lo ≤ hi) (perm : ys.Perm xs) (pre : ys.take lo = xs.take lo)
    (post : ys.drop hi = xs.drop hi) :
    ((ys.take hi).drop lo).Perm ((xs.take hi).drop lo) := by
  have beforeHi : (ys.take hi).Perm (xs.take hi) := by
    apply (List.perm_append_right_iff (xs.drop hi)).mp
    rw [List.take_append_drop, ← post, List.take_append_drop]
    exact perm
  have eq : (ys.take hi).take lo = (xs.take hi).take lo := by
    simp [List.take_take, Nat.min_eq_left ordered, pre]
  apply (List.perm_append_left_iff ((xs.take hi).take lo)).mp
  rw [List.take_append_drop, ← eq, List.take_append_drop]
  exact beforeHi

private theorem memberIndex {xs : List Nat} {lo hi x : Nat}
    (member : x ∈ (xs.take hi).drop lo) :
    ∃ k, lo ≤ k ∧ k < hi ∧ read xs k = x := by
  obtain ⟨i, atIndex⟩ := List.mem_iff_getElem?.mp member
  rw [List.getElem?_drop, List.getElem?_take] at atIndex
  split at atIndex
  next h => exact ⟨lo + i, by omega, h, by simp [M4.Partition.read, atIndex]⟩
  next => contradiction

private theorem rank {xs ys : List Nat} {lo hi mid value : Nat}
    (left : lo ≤ mid) (right : mid < hi) (valid : hi ≤ ys.length)
    (pivot : read ys mid = value)
    (lt : ∀ k, lo ≤ k → k < mid → read ys k < value)
    (ge : ∀ k, mid < k → k < hi → value ≤ read ys k)
    (perm : ((ys.take hi).drop lo).Perm ((xs.take hi).drop lo)) :
    mid = lo + (((xs.take hi).drop lo).filter (fun x => decide (x < value))).length := by
  let smaller := fun x => decide (x < value)
  have before : ((ys.take mid).drop lo).filter smaller = (ys.take mid).drop lo := by
    apply List.filter_eq_self.mpr
    intro x member
    obtain ⟨k, low, high, rfl⟩ := memberIndex member
    exact decide_eq_true (lt k low high)
  have after : ((ys.take hi).drop mid).filter smaller = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x member
    obtain ⟨k, low, high, rfl⟩ := memberIndex member
    have h : value ≤ read ys k := by
      by_cases eq : mid = k
      · simp [← eq, pivot]
      · exact ge k (by omega) high
    exact fun bad => Nat.not_lt_of_ge h (of_decide_eq_true bad)
  have parts := List.take_append_drop (mid - lo) ((ys.take hi).drop lo)
  rw [List.take_drop, List.take_take, List.drop_drop, Nat.add_sub_of_le left,
      Nat.min_eq_left (Nat.le_of_lt right)] at parts
  rw [← (perm.filter smaller).length_eq, ← parts, List.filter_append, before, after,
      List.append_nil, List.length_drop, List.length_take, Nat.min_eq_left (by omega)]
  omega

private theorem inheritBound {xs ys : List Nat} {lo hi : Nat}
    (valid : hi ≤ xs.length) (bound : Bounded xs lo hi)
    (perm : ys.Perm xs) (pre : ys.take lo = xs.take lo)
    (post : ys.drop hi = xs.drop hi) : Bounded ys lo hi := by
  intro positive k low high
  have window := windowPerm (show lo ≤ hi by omega) perm pre post
  have old : read ys (lo - 1) = read xs (lo - 1) := by
    have lt : lo - 1 < lo := by omega
    unfold M4.Partition.read
    rw [← List.getElem?_take_of_lt lt, pre, List.getElem?_take_of_lt lt]
  have member : read ys k ∈ (ys.take hi).drop lo := by
    apply List.mem_iff_getElem?.mpr
    refine ⟨k - lo, ?_⟩
    have len := perm.length_eq
    rw [List.getElem?_drop, Nat.add_sub_of_le low, List.getElem?_take_of_lt high]
    simp [M4.Partition.read, List.getElem?_eq_getElem (show k < ys.length by omega)]
  obtain ⟨i, low', high', same⟩ := memberIndex (window.mem_iff.mp member)
  rw [old, ← same]
  exact bound positive i low' high'

/-- Both possible recursive ranges shrink and satisfy the predecessor
    invariant immediately after the call, regardless of which is smaller. -/
theorem checked (xs : List Nat) (lo hi p : Nat)
    (fits : xs.length < Target.intLimit) (pLo : lo ≤ p) (pHi : p < hi)
    (valid : hi ≤ xs.length) (bound : Bounded xs lo hi) :
    ∃ (mid : Nat) (flag : Bool) (ys : List Nat),
      interpreted xs lo hi p = some ((mid : Int), flag, ys) ∧
      lo ≤ mid ∧ mid < hi ∧ ys.length = xs.length ∧
      mid = lo + (((xs.take hi).drop lo).filter (fun x => decide (x < read xs p))).length ∧
      mid - lo < hi - lo ∧ hi - (mid + 1) < hi - lo ∧
      Bounded ys lo mid ∧ Bounded ys (mid + 1) hi := by
  obtain ⟨mid, flag, ys, output, left, right, len, pivot, lt, ge, perm, pre, post, _, _⟩ :=
    Proof.proved xs lo hi p fits pLo pHi valid
  refine ⟨mid, flag, ys, ?_, left, right, len, ?_, by omega, by omega, ?_, ?_⟩
  · rw [← validated.2.2.2]
    exact output
  · exact rank left right (by omega) pivot lt ge (windowPerm (by omega) perm pre post)
  · intro positive k low high
    exact inheritBound valid bound perm pre post positive k low (by omega)
  · intro _ k low high
    rw [Nat.add_sub_cancel, pivot]
    exact ge k low high

#print axioms checked
