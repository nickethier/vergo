import InsertionStep

namespace M4.PartialStep

open M4.InsertionStep

/-- When the range starts after index zero, its predecessor is a lower bound
for every entry in the range. -/
def Bounded (xs : List Nat) (lo hi : Nat) : Prop :=
  0 < lo → ∀ k, lo ≤ k → k < hi → read xs (lo - 1) ≤ read xs k

theorem bounded_swapLeft {xs : List Nat} {lo hi j : Nat}
    (hlo : lo < j) (hj : j < hi) (hhi : hi ≤ xs.length)
    (hb : Bounded xs lo hi) : Bounded (swapLeft xs j) lo hi := by
  intro hloPos k hklo hkhi
  rw [swapLeft_read_exterior hlo hj (.inl (by omega))]
  by_cases hkj : k = j
  · subst k
    rw [swapLeft_read_right (by omega) (by omega)]
    exact hb hloPos (j - 1) (by omega) (by omega)
  · by_cases hkp : k = j - 1
    · rw [hkp, swapLeft_read_left (by omega)]
      exact hb hloPos j (by omega) hj
    · rw [swapLeft_read_other hkp hkj]
      exact hb hloPos k hklo hkhi

theorem lt_of_move_left {xs : List Nat} {lo hi j : Nat}
    (hb : Bounded xs lo hi) (hlo : lo ≤ j) (hj : j < hi)
    (hjPos : 0 < j) (hm : read xs j < read xs (j - 1)) : lo < j := by
  by_cases heq : lo = j
  · subst j
    exact False.elim ((Nat.not_lt_of_ge (hb hjPos lo (Nat.le_refl _) hj)) hm)
  · omega

theorem sortedSegment_single (xs : List Nat) (lo : Nat) :
    SortedSegment xs lo (lo + 1) := by
  intro a b ha hab hb
  omega

theorem sortedSegment_mono {xs : List Nat} {lo hi endIndex : Nat}
    (hs : SortedSegment xs lo hi) (h : endIndex ≤ hi) :
    SortedSegment xs lo endIndex := by
  intro a b ha hab hb
  exact hs ha hab (by omega)

theorem sortedSegment_extend {xs : List Nat} {lo i : Nat}
    (hs : SortedSegment xs lo i) (h : read xs (i - 1) ≤ read xs i) :
    SortedSegment xs lo (i + 1) := by
  intro a b ha hab hb
  by_cases hbi : b = i
  · subst b
    by_cases hap : a = i - 1
    · simpa [hap] using h
    · exact Nat.le_trans (hs ha (by omega) (by omega)) h
  · exact hs ha hab (by omega)

theorem sortedSegment_swapLeft_after {xs : List Nat} {lo hi j : Nat}
    (hs : SortedSegment xs lo hi) (hj : hi < j) :
    SortedSegment (swapLeft xs j) lo hi := by
  intro a b ha hab hb
  rw [swapLeft_read_other (by omega) (by omega),
    swapLeft_read_other (by omega) (by omega)]
  exact hs ha hab hb

/-- A rank counts down the remaining loop visits. Each round can scan to
the end, shift one key left and shift one entry right. -/
def outerRank (hi c : Nat) : Nat := 1 + (5 - c) * (3 * hi + 3)

def scanRank (hi c i : Nat) : Nat :=
  (4 - c) * (3 * hi + 3) + 2 * hi + 3 + (hi - i)

def leftRank (hi c j : Nat) : Nat :=
  (4 - c) * (3 * hi + 3) + hi + 2 + j

def rightRank (hi c j : Nat) : Nat :=
  (4 - c) * (3 * hi + 3) + 2 + (hi - j)

theorem positive_outer (hi c : Nat) : 0 < outerRank hi c := by
  unfold outerRank
  omega

theorem positive_scan (hi c i : Nat) : 0 < scanRank hi c i := by
  unfold scanRank
  omega

theorem positive_left (hi c j : Nat) : 0 < leftRank hi c j := by
  unfold leftRank
  omega

theorem positive_right (hi c j : Nat) : 0 < rightRank hi c j := by
  unfold rightRank
  omega

theorem outer_to_scan {hi c i : Nat} (hc : c < 5) :
    scanRank hi c i < outerRank hi c := by
  unfold scanRank outerRank
  rw [show 5 - c = (4 - c) + 1 by omega, Nat.add_mul]
  omega

theorem scan_advance {hi c i : Nat} (hiActive : i < hi) :
    scanRank hi c (i + 1) < scanRank hi c i := by
  unfold scanRank
  omega

theorem scan_to_left {hi c i : Nat} (hiActive : i < hi) :
    leftRank hi c (i - 1) < scanRank hi c i := by
  unfold leftRank scanRank
  omega

theorem scan_to_right {hi c i : Nat} :
    rightRank hi c (i + 1) < scanRank hi c i := by
  unfold rightRank scanRank
  omega

theorem scan_to_outer {hi c i : Nat} :
    outerRank hi (c + 1) < scanRank hi c i := by
  unfold outerRank scanRank
  rw [show 5 - (c + 1) = 4 - c by omega]
  omega

theorem left_advance {hi c j : Nat} (hj : 0 < j) :
    leftRank hi c (j - 1) < leftRank hi c j := by
  unfold leftRank
  omega

theorem left_to_right {hi c j jRight : Nat} (hRight : 0 < jRight)
    (hhi : 0 < hi) : rightRank hi c jRight < leftRank hi c j := by
  unfold rightRank leftRank
  omega

theorem left_to_outer {hi c j : Nat} :
    outerRank hi (c + 1) < leftRank hi c j := by
  unfold outerRank leftRank
  rw [show 5 - (c + 1) = 4 - c by omega]
  omega

theorem right_advance {hi c j : Nat} (hj : j < hi) :
    rightRank hi c (j + 1) < rightRank hi c j := by
  unfold rightRank
  omega

theorem right_to_outer {hi c j : Nat} :
    outerRank hi (c + 1) < rightRank hi c j := by
  unfold outerRank rightRank
  rw [show 5 - (c + 1) = 4 - c by omega]
  omega

theorem initialRank {hi n : Nat} (hhi : hi ≤ n) :
    outerRank hi 0 ≤ 20 * (n + 1) := by
  unfold outerRank
  omega

end M4.PartialStep
