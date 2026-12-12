import Std

namespace M4.InsertionStep

/-- Array reads in the model are total; the loop bounds justify every read. -/
def read (xs : List Nat) (i : Nat) : Nat := xs[i]?.getD 0

/-- Swap the moving key at `j` with its left neighbor. -/
def swapLeft (xs : List Nat) (j : Nat) : List Nat :=
  (xs.set j (read xs (j - 1))).set (j - 1) (read xs j)

@[simp] theorem swapLeft_length (xs : List Nat) (j : Nat) :
    (swapLeft xs j).length = xs.length := by
  simp [swapLeft]

theorem swapLeft_perm {xs : List Nat} {j : Nat} (hj : j < xs.length) :
    (swapLeft xs j).Perm xs := by
  have hp : j - 1 < xs.length := by omega
  simpa [swapLeft, read, List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hj] using
    List.set_set_perm (as := xs) hj hp

theorem swapLeft_getElem?_other {xs : List Nat} {j k : Nat}
    (hp : k ≠ j - 1) (hj : k ≠ j) :
    (swapLeft xs j)[k]? = xs[k]? := by
  simp [swapLeft, List.getElem?_set_ne (Ne.symm hp),
    List.getElem?_set_ne (Ne.symm hj)]

theorem swapLeft_read_other {xs : List Nat} {j k : Nat}
    (hp : k ≠ j - 1) (hj : k ≠ j) :
    read (swapLeft xs j) k = read xs k :=
  congrArg (·.getD 0) (swapLeft_getElem?_other hp hj)

theorem swapLeft_read_left {xs : List Nat} {j : Nat} (hj : j < xs.length) :
    read (swapLeft xs j) (j - 1) = read xs j := by
  have hp : j - 1 < (xs.set j (read xs (j - 1))).length := by
    simp
    omega
  unfold swapLeft
  unfold read
  unfold read at hp
  rw [List.getElem?_set_self hp]
  rfl

theorem swapLeft_read_right {xs : List Nat} {j : Nat}
    (hpos : 0 < j) (hj : j < xs.length) :
    read (swapLeft xs j) j = read xs (j - 1) := by
  have hp : j - 1 ≠ j := by omega
  unfold swapLeft
  unfold read
  rw [List.getElem?_set_ne hp, List.getElem?_set_self hj]
  rfl

theorem swapLeft_getElem?_exterior {xs : List Nat} {lo hi j k : Nat}
    (hlo : lo < j) (hhi : j < hi) (hk : k < lo ∨ hi ≤ k) :
    (swapLeft xs j)[k]? = xs[k]? :=
  swapLeft_getElem?_other (by omega) (by omega)

theorem swapLeft_read_exterior {xs : List Nat} {lo hi j k : Nat}
    (hlo : lo < j) (hhi : j < hi) (hk : k < lo ∨ hi ≤ k) :
    read (swapLeft xs j) k = read xs k :=
  congrArg (·.getD 0) (swapLeft_getElem?_exterior hlo hhi hk)

/-- The segment is sorted after removing the key, and the key is at
most every entry to its right within the segment. -/
def KeyInvariant (xs : List Nat) (lo hi j : Nat) : Prop :=
  (∀ ⦃a b⦄, lo ≤ a → a < b → b < hi → a ≠ j → b ≠ j →
    read xs a ≤ read xs b) ∧
  (∀ ⦃k⦄, j < k → k < hi → read xs j ≤ read xs k)

def SortedSegment (xs : List Nat) (lo hi : Nat) : Prop :=
  ∀ ⦃a b⦄, lo ≤ a → a < b → b < hi → read xs a ≤ read xs b

theorem keyInvariant_of_sortedPrefix {xs : List Nat} {lo j : Nat}
    (hsorted : SortedSegment xs lo j) :
    KeyInvariant xs lo (j + 1) j := by
  constructor
  · intro a b ha hab hb _ hbj
    exact hsorted ha hab (by omega)
  · intro k hjk hk
    omega

theorem swapLeft_invariant {xs : List Nat} {lo hi j : Nat}
    (hlo : lo < j) (hj : j < hi) (hhi : hi ≤ xs.length)
    (hinv : KeyInvariant xs lo hi j) (hmove : read xs j < read xs (j - 1)) :
    KeyInvariant (swapLeft xs j) lo hi (j - 1) := by
  have hjLength : j < xs.length := by omega
  have hpos : 0 < j := by omega
  have hleft := swapLeft_read_left hjLength
  have hright := swapLeft_read_right hpos hjLength
  obtain ⟨hsorted, hkey⟩ := hinv
  constructor
  · intro a b ha hab hb hap hbp
    by_cases haj : a = j
    · subst a
      rw [hright, swapLeft_read_other hbp (by omega)]
      exact hsorted (by omega) (by omega) hb (by omega) (by omega)
    · by_cases hbj : b = j
      · subst b
        rw [swapLeft_read_other hap haj, hright]
        exact hsorted ha (by omega) (by omega) haj (by omega)
      · rw [swapLeft_read_other hap haj, swapLeft_read_other hbp hbj]
        exact hsorted ha hab hb haj hbj
  · intro k hpk hk
    rw [hleft]
    by_cases hkj : k = j
    · subst k
      rw [hright]
      exact Nat.le_of_lt hmove
    · rw [swapLeft_read_other (by omega) hkj]
      exact hkey (by omega) hk

theorem sortedSegment_of_stop {xs : List Nat} {lo hi j : Nat}
    (hinv : KeyInvariant xs lo hi j)
    (hstop : j = lo ∨ read xs (j - 1) ≤ read xs j) :
    SortedSegment xs lo hi := by
  obtain ⟨hsorted, hkey⟩ := hinv
  intro a b ha hab hb
  by_cases haj : a = j
  · subst a
    exact hkey hab hb
  · by_cases hbj : b = j
    · subst b
      have hpj : j - 1 < j := by omega
      have hbefore : read xs (j - 1) ≤ read xs j :=
        hstop.resolve_left (by omega)
      by_cases hap : a = j - 1
      · simpa [hap] using hbefore
      · exact Nat.le_trans (hsorted ha (by omega) (by omega) haj (by omega)) hbefore
    · exact hsorted ha hab hb haj hbj

end M4.InsertionStep
