import Partition

namespace M4.Ordinary

open M4.Partition (read swap swap_read_left swap_read_right swap_read_other)

/-- After parking the pivot, no value at least as large precedes a smaller one. -/
def Ready (parked : List Nat) (lo hi pivotValue : Nat) : Prop :=
  ∀ k l, lo < k → k < l → l < hi →
    pivotValue ≤ read parked k → pivotValue ≤ read parked l

/-- The pivot stays at `lo` while the scans process the unknown interval `[i, upper)`. -/
structure Inv (lo hi pivotValue : Nat) (xs : List Nat) (i upper : Nat) : Prop where
  leftBound : lo < i
  window : i ≤ upper
  rightBound : upper ≤ hi
  fits : hi ≤ xs.length
  pivot_eq : read xs lo = pivotValue
  left : ∀ k, lo < k → k < i → read xs k < pivotValue
  right : ∀ k, upper ≤ k → k < hi → pivotValue ≤ read xs k

theorem Inv.init {lo hi p : Nat} {xs : List Nat}
    (hlo : lo < hi) (hfits : hi ≤ xs.length) (_hplo : lo ≤ p) (hphi : p < hi) :
    Inv lo hi (read xs p) (swap xs lo p) (lo + 1) hi := by
  refine ⟨by omega, by omega, Nat.le_refl _, by simpa using hfits,
    swap_read_left (by omega) (by omega), ?_, ?_⟩
  · intro k hkl hki
    omega
  · intro k hhk hkh
    omega

theorem Inv.advanceLeft {lo hi pivotValue : Nat} {xs : List Nat} {i upper : Nat}
    (hinv : Inv lo hi pivotValue xs i upper) (hopen : i < upper)
    (hlt : read xs i < pivotValue) :
    Inv lo hi pivotValue xs (i + 1) upper := by
  have hleft := hinv.leftBound
  refine ⟨by omega, by omega, hinv.rightBound, hinv.fits, hinv.pivot_eq, ?_, hinv.right⟩
  intro k hkl hki
  by_cases hke : k = i
  · simpa [hke] using hlt
  · exact hinv.left k hkl (by omega)

theorem Inv.advanceRight {lo hi pivotValue : Nat} {xs : List Nat} {i upper : Nat}
    (hinv : Inv lo hi pivotValue xs i upper) (hopen : i < upper)
    (hge : pivotValue ≤ read xs (upper - 1)) :
    Inv lo hi pivotValue xs i (upper - 1) := by
  have hright := hinv.rightBound
  refine ⟨hinv.leftBound, by omega, by omega, hinv.fits, hinv.pivot_eq, hinv.left, ?_⟩
  intro k hku hkh
  by_cases hke : k = upper - 1
  · simpa [hke] using hge
  · exact hinv.right k (by omega) hkh

theorem Inv.blockedSeparated {pivotValue : Nat} {xs : List Nat} {i upper : Nat}
    (hopen : i < upper) (hge : pivotValue ≤ read xs i)
    (hlt : read xs (upper - 1) < pivotValue) : i < upper - 1 := by
  have hne : i ≠ upper - 1 := by
    intro h
    rw [h] at hge
    omega
  omega

theorem Inv.advanceSwap {lo hi pivotValue : Nat} {xs : List Nat} {i upper : Nat}
    (hinv : Inv lo hi pivotValue xs i upper) (hopen : i < upper)
    (hge : pivotValue ≤ read xs i) (hlt : read xs (upper - 1) < pivotValue) :
    Inv lo hi pivotValue (swap xs i (upper - 1)) (i + 1) (upper - 1) := by
  have hsep := blockedSeparated hopen hge hlt
  have hleft := hinv.leftBound
  have hright := hinv.rightBound
  have hfits := hinv.fits
  have hiRead := swap_read_left (xs := xs) (i := i) (j := upper - 1) (by omega) (by omega)
  have hjRead := swap_read_right (xs := xs) (i := i) (j := upper - 1) (by omega)
  refine ⟨by omega, by omega, by omega, by simpa using hfits, ?_, ?_, ?_⟩
  · rw [swap_read_other (by omega) (by omega)]
    exact hinv.pivot_eq
  · intro k hkl hki
    by_cases hke : k = i
    · subst k
      rw [hiRead]
      exact hlt
    · rw [swap_read_other hke (by omega)]
      exact hinv.left k hkl (by omega)
  · intro k hkj hkh
    by_cases hke : k = upper - 1
    · subst k
      rw [hjRead]
      exact hge
    · rw [swap_read_other (by omega) hke]
      exact hinv.right k (by omega) hkh

theorem Inv.ready {lo hi pivotValue : Nat} {xs : List Nat} {i upper : Nat}
    (hinv : Inv lo hi pivotValue xs i upper) (hclosed : upper ≤ i) :
    Ready xs lo hi pivotValue := by
  intro k l hkl hkl' hlh hge
  have hki : i ≤ k := by
    by_cases hlt : k < i
    · have := hinv.left k hkl hlt
      omega
    · omega
  exact hinv.right l (by omega) hlh

theorem Inv.not_ready {lo hi pivotValue : Nat} {xs : List Nat} {i upper : Nat}
    (hinv : Inv lo hi pivotValue xs i upper) (hopen : i < upper)
    (hge : pivotValue ≤ read xs i) (hlt : read xs (upper - 1) < pivotValue) :
    ¬ Ready xs lo hi pivotValue := by
  intro hready
  have hright := hinv.rightBound
  have := hready i (upper - 1) hinv.leftBound (blockedSeparated hopen hge hlt) (by omega) hge
  omega

theorem Inv.finish {lo hi pivotValue : Nat} {xs : List Nat} {i upper : Nat}
    (hinv : Inv lo hi pivotValue xs i upper) (hclosed : upper ≤ i) :
    read (swap xs (upper - 1) lo) (upper - 1) = pivotValue ∧
    (∀ k, lo ≤ k → k < upper - 1 → read (swap xs (upper - 1) lo) k < pivotValue) ∧
    (∀ k, upper - 1 < k → k < hi → pivotValue ≤ read (swap xs (upper - 1) lo) k) := by
  have hleft := hinv.leftBound
  have hwindow := hinv.window
  have hright := hinv.rightBound
  have hfits := hinv.fits
  refine ⟨(swap_read_left (by omega) (by omega)).trans hinv.pivot_eq, ?_, ?_⟩
  · intro k hkl hkj
    by_cases hke : k = lo
    · subst k
      rw [swap_read_right (by omega)]
      exact hinv.left (upper - 1) (by omega) (by omega)
    · rw [swap_read_other (by omega) hke]
      exact hinv.left k (by omega) (by omega)
  · intro k hjk hkh
    rw [swap_read_other (by omega) (by omega)]
    exact hinv.right k (by omega) hkh

end M4.Ordinary
