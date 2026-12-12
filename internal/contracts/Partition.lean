import Std

namespace M4.Partition

/-- The modeled reads are total. The loop invariant justifies each index. -/
def read (xs : List Nat) (i : Nat) : Nat :=
  xs[i]?.getD 0

/-- The two stores of a Go multiple assignment use the original values. -/
def swap (xs : List Nat) (i j : Nat) : List Nat :=
  (xs.set i (read xs j)).set j (read xs i)

@[simp] theorem length_swap (xs : List Nat) (i j : Nat) :
    (swap xs i j).length = xs.length := by
  simp [swap]

theorem swap_perm {xs : List Nat} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) : (swap xs i j).Perm xs := by
  simpa [swap, read, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using
    List.set_set_perm (as := xs) hi hj

theorem swap_getElem?_other {xs : List Nat} {i j k : Nat}
    (hki : k ≠ i) (hkj : k ≠ j) : (swap xs i j)[k]? = xs[k]? := by
  simp [swap, List.getElem?_set_ne (Ne.symm hki), List.getElem?_set_ne (Ne.symm hkj)]

theorem swap_read_other {xs : List Nat} {i j k : Nat}
    (hki : k ≠ i) (hkj : k ≠ j) : read (swap xs i j) k = read xs k :=
  congrArg (·.getD 0) (swap_getElem?_other hki hkj)

theorem swap_read_right {xs : List Nat} {i j : Nat}
    (hj : j < xs.length) : read (swap xs i j) j = read xs i := by
  have hjSet : j < (xs.set i (read xs j)).length := by simpa using hj
  unfold swap
  unfold read at hjSet ⊢
  rw [List.getElem?_set_self hjSet]
  rfl

theorem swap_read_left {xs : List Nat} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    read (swap xs i j) i = read xs j := by
  by_cases hij : i = j
  · subst j
    exact swap_read_right hj
  · unfold swap read
    rw [List.getElem?_set_ne (Ne.symm hij), List.getElem?_set_self hi]
    rfl

theorem swap_getElem?_exterior {xs : List Nat} {lo hi i j k : Nat}
    (hli : lo ≤ i) (hih : i < hi) (hlj : lo ≤ j) (hjh : j < hi)
    (hk : k < lo ∨ hi ≤ k) : (swap xs i j)[k]? = xs[k]? :=
  swap_getElem?_other (by omega) (by omega)

/-- The unknown interval is `[i, upper)`, where `upper` is one past the
current right scan index. The two processed intervals are already partitioned. -/
structure Inv (lo hi pivotValue : Nat) (xs : List Nat) (i upper : Nat) : Prop where
  leftBound : lo < i
  window : i ≤ upper
  rightBound : upper ≤ hi
  fits : hi ≤ xs.length
  lower : ∀ k, lo ≤ k → k < hi → pivotValue ≤ read xs k
  left : ∀ k, lo ≤ k → k < i → read xs k = pivotValue
  right : ∀ k, upper ≤ k → k < hi → pivotValue < read xs k

theorem Inv.pivot_eq {lo hi pivotValue : Nat} {xs : List Nat} {i upper : Nat}
    (hinv : Inv lo hi pivotValue xs i upper) : read xs lo = pivotValue :=
  hinv.left lo (Nat.le_refl _) hinv.leftBound

theorem Inv.init {lo hi p : Nat} {xs : List Nat}
    (hlo : lo < hi) (hfits : hi ≤ xs.length) (hplo : lo ≤ p) (hphi : p < hi)
    (hmin : ∀ k, lo ≤ k → k < hi → read xs p ≤ read xs k) :
    Inv lo hi (read xs p) (swap xs lo p) (lo + 1) hi := by
  have hleft := swap_read_left (xs := xs) (i := lo) (j := p) (by omega) (by omega)
  have hright := swap_read_right (xs := xs) (i := lo) (j := p) (by omega)
  refine ⟨by omega, by omega, Nat.le_refl _, by simpa using hfits, ?_, ?_, ?_⟩
  · intro k hkl hkh
    by_cases hka : k = lo
    · subst k
      simp [hleft]
    · by_cases hkp : k = p
      · subst k
        rw [hright]
        exact hmin lo (Nat.le_refl _) hlo
      · rw [swap_read_other hka hkp]
        exact hmin k hkl hkh
  · intro k hkl hki
    obtain rfl : k = lo := by omega
    exact hleft
  · intro k hhk hkh
    omega

theorem Inv.advanceLeft {lo hi pivotValue : Nat} {xs : List Nat} {i upper : Nat}
    (hinv : Inv lo hi pivotValue xs i upper) (hopen : i < upper)
    (heq : read xs i = pivotValue) :
    Inv lo hi pivotValue xs (i + 1) upper := by
  have hleft := hinv.leftBound
  refine ⟨by omega, by omega, hinv.rightBound, hinv.fits, hinv.lower, ?_, hinv.right⟩
  intro k hkl hki
  by_cases hke : k = i
  · simpa [hke] using heq
  · exact hinv.left k hkl (by omega)

theorem Inv.advanceRight {lo hi pivotValue : Nat} {xs : List Nat} {i upper : Nat}
    (hinv : Inv lo hi pivotValue xs i upper) (hopen : i < upper)
    (hgt : pivotValue < read xs (upper - 1)) :
    Inv lo hi pivotValue xs i (upper - 1) := by
  have hright := hinv.rightBound
  refine ⟨hinv.leftBound, by omega, by omega, hinv.fits, hinv.lower, hinv.left, ?_⟩
  intro k hku hkh
  by_cases hke : k = upper - 1
  · simpa [hke] using hgt
  · exact hinv.right k (by omega) hkh

theorem Inv.advanceSwap {lo hi pivotValue : Nat} {xs : List Nat} {i upper : Nat}
    (hinv : Inv lo hi pivotValue xs i upper) (hopen : i < upper)
    (hgt : pivotValue < read xs i) (heq : read xs (upper - 1) = pivotValue) :
    Inv lo hi pivotValue (swap xs i (upper - 1)) (i + 1) (upper - 1) := by
  have hsep : i < upper - 1 := by
    have hne : i ≠ upper - 1 := by
      intro h
      rw [h, heq] at hgt
      exact Nat.lt_irrefl _ hgt
    omega
  have hleft := hinv.leftBound
  have hright := hinv.rightBound
  have hfits := hinv.fits
  have hiRead := swap_read_left (xs := xs) (i := i) (j := upper - 1) (by omega) (by omega)
  have hjRead := swap_read_right (xs := xs) (i := i) (j := upper - 1) (by omega)
  refine ⟨by omega, by omega, by omega, by simpa using hfits, ?_, ?_, ?_⟩
  · intro k hkl hkh
    by_cases hki : k = i
    · subst k
      simp [hiRead, heq]
    · by_cases hkj : k = upper - 1
      · subst k
        rw [hjRead]
        exact Nat.le_of_lt hgt
      · rw [swap_read_other hki hkj]
        exact hinv.lower k hkl hkh
  · intro k hkl hki
    by_cases hke : k = i
    · subst k
      exact hiRead.trans heq
    · rw [swap_read_other hke (by omega)]
      exact hinv.left k hkl (by omega)
  · intro k hkj hkh
    by_cases hke : k = upper - 1
    · subst k
      rw [hjRead]
      exact hgt
    · rw [swap_read_other (by omega) hke]
      exact hinv.right k (by omega) hkh

theorem Inv.finish {lo hi pivotValue : Nat} {xs : List Nat} {i upper : Nat}
    (hinv : Inv lo hi pivotValue xs i upper) (hclosed : upper ≤ i) :
    (∀ k, lo ≤ k → k < i → read xs k = pivotValue) ∧
    (∀ k, i ≤ k → k < hi → pivotValue < read xs k) := by
  refine ⟨hinv.left, ?_⟩
  intro k hik hkh
  exact hinv.right k (by omega) hkh

end M4.Partition
