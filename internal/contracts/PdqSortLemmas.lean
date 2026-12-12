import Std

namespace M4.PdqSort

def read (xs : List Nat) (i : Nat) : Nat := xs[i]?.getD 0

/-- A transformation from `xs` to `ys` confined to `[lo, hi)`. -/
def Frame (xs ys : List Nat) (lo hi : Nat) : Prop :=
  ys.length = xs.length ∧ ys.Perm xs ∧ ys.take lo = xs.take lo ∧ ys.drop hi = xs.drop hi

theorem frame_trans {xs ys zs : List Nat} {lo hi : Nat}
    (hxy : Frame xs ys lo hi) (hyz : Frame ys zs lo hi) : Frame xs zs lo hi := by
  obtain ⟨hlen, hperm, htake, hdrop⟩ := hxy
  obtain ⟨hlen', hperm', htake', hdrop'⟩ := hyz
  exact ⟨hlen'.trans hlen, hperm'.trans hperm, htake'.trans htake, hdrop'.trans hdrop⟩

theorem frame_subrange {xs ys : List Nat} {lo hi a b : Nat}
    (hla : lo ≤ a) (hbh : b ≤ hi) (h : Frame xs ys a b) : Frame xs ys lo hi := by
  obtain ⟨hlen, hperm, htake, hdrop⟩ := h
  refine ⟨hlen, hperm, ?_, ?_⟩
  · simpa [List.take_take, Nat.min_eq_left hla] using congrArg (List.take lo) htake
  · have hb : b + (hi - b) = hi := by omega
    simpa [List.drop_drop, hb] using congrArg (List.drop (hi - b)) hdrop

theorem frame_read_before {xs ys : List Nat} {lo hi k : Nat}
    (h : Frame xs ys lo hi) (hk : k < lo) : read ys k = read xs k := by
  simpa [read, List.getElem?_take_of_lt hk] using
    congrArg (fun l : List Nat => l[k]?.getD 0) h.2.2.1

theorem frame_read_after {xs ys : List Nat} {lo hi k : Nat}
    (h : Frame xs ys lo hi) (hk : hi ≤ k) : read ys k = read xs k := by
  have heq : hi + (k - hi) = k := by omega
  simpa [read, List.getElem?_drop, heq] using
    congrArg (fun l : List Nat => l[k - hi]?.getD 0) h.2.2.2

/-- Cancel the unchanged prefix and suffix from the whole-list permutation. -/
theorem frame_window_perm {xs ys : List Nat} {lo hi : Nat}
    (hle : lo ≤ hi) (h : Frame xs ys lo hi) :
    ((ys.drop lo).take (hi - lo)).Perm ((xs.drop lo).take (hi - lo)) := by
  obtain ⟨_, hperm, htake, hdrop⟩ := h
  have decompose (l : List Nat) :
      l.take lo ++ ((l.drop lo).take (hi - lo) ++ l.drop hi) = l := by
    have heq : lo + (hi - lo) = hi := by omega
    have hdrop' : (l.drop lo).drop (hi - lo) = l.drop hi := by rw [List.drop_drop, heq]
    rw [← hdrop', List.take_append_drop, List.take_append_drop]
  rw [← decompose ys, ← decompose xs, htake, hdrop] at hperm
  exact (List.perm_append_right_iff _).mp ((List.perm_append_left_iff _).mp hperm)

private theorem read_window {xs : List Nat} {lo hi i : Nat} (hi' : i < hi - lo) :
    read ((xs.drop lo).take (hi - lo)) i = read xs (lo + i) := by
  simp [read, List.getElem?_take_of_lt hi', List.getElem?_drop]

private theorem read_eq_getElem {xs : List Nat} {i : Nat} (h : i < xs.length) :
    read xs i = xs[i] := by simp [read, List.getElem?_eq_getElem h]

private theorem window_length {xs : List Nat} {lo hi : Nat} (h : hi ≤ xs.length) :
    ((xs.drop lo).take (hi - lo)).length = hi - lo := by
  simp [Nat.min_eq_left (show hi - lo ≤ xs.length - lo by omega)]

/-- Any pointwise value property transfers across an in-window permutation. -/
theorem window_perm_preserves {xs ys : List Nat} {lo hi : Nat} {p : Nat → Prop}
    (h : Frame xs ys lo hi) (hp : ∀ k, lo ≤ k → k < hi → p (read xs k)) :
    ∀ k, lo ≤ k → k < hi → p (read ys k) := by
  intro k hkl hkh
  have hlen := h.1
  by_cases hky : ys.length ≤ k
  · have hkx : xs.length ≤ k := by omega
    simpa [read, List.getElem?_eq_none hky, List.getElem?_eq_none hkx] using hp k hkl hkh
  have hperm := frame_window_perm (by omega) h
  let ix := k - lo
  have hix : ix < hi - lo := by dsimp [ix]; omega
  have hk : lo + ix = k := by dsimp [ix]; omega
  have hiMem : read ys k ∈ (ys.drop lo).take (hi - lo) := by
    have hidx : ix < ((ys.drop lo).take (hi - lo)).length := by
      simp only [List.length_take, List.length_drop, Nat.lt_min]
      exact ⟨hix, by dsimp [ix]; omega⟩
    refine List.mem_iff_getElem.mpr ⟨ix, hidx, ?_⟩
    rw [← read_eq_getElem hidx, read_window hix, hk]
  obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp (hperm.mem_iff.mp hiMem)
  have hj' := Nat.lt_of_lt_of_le hj (List.length_take_le (hi - lo) (xs.drop lo))
  rw [← read_eq_getElem, read_window hj'] at hjEq
  exact hjEq ▸ hp (lo + j) (by omega) (by omega)

theorem window_perm_preserves_lower {xs ys : List Nat} {lo hi : Nat}
    (hlo : 0 < lo)
    (hlower : ∀ k, lo ≤ k → k < hi → read xs (lo - 1) ≤ read xs k)
    (h : Frame xs ys lo hi) :
    read ys (lo - 1) = read xs (lo - 1) ∧
      ∀ k, lo ≤ k → k < hi → read ys (lo - 1) ≤ read ys k := by
  have heq := frame_read_before h (k := lo - 1) (by omega)
  exact ⟨heq, by rw [heq]; exact window_perm_preserves h hlower⟩

theorem reverse_pivot_remap {lo hi pivot : Nat} (hplo : lo ≤ pivot) (hphi : pivot < hi) :
    lo ≤ (hi - 1) - (pivot - lo) ∧ (hi - 1) - (pivot - lo) < hi ∧
      (hi - 1) - (pivot - lo) = lo + (hi - 1 - pivot) := by omega

theorem reverse_pivot_read {xs ys : List Nat} {lo hi pivot : Nat}
    (hplo : lo ≤ pivot) (hphi : pivot < hi) (hfits : hi ≤ xs.length)
    (hrev : (ys.drop lo).take (hi - lo) = ((xs.drop lo).take (hi - lo)).reverse) :
    read ys ((hi - 1) - (pivot - lo)) = read xs pivot := by
  let i := hi - 1 - pivot
  have hi' : i < hi - lo := by dsimp [i]; omega
  have hp' : pivot - lo < hi - lo := by omega
  have hp : lo + (pivot - lo) = pivot := by omega
  have hlen := window_length (lo := lo) hfits
  have hidx : i + (pivot - lo) + 1 = ((xs.drop lo).take (hi - lo)).length := by
    dsimp [i]
    omega
  calc
    read ys ((hi - 1) - (pivot - lo)) = read ((ys.drop lo).take (hi - lo)) i := by
      rw [read_window hi', (reverse_pivot_remap hplo hphi).2.2]
    _ = read ((xs.drop lo).take (hi - lo)) (pivot - lo) := by
      rw [hrev, read, read, List.getElem?_reverse' hidx]
    _ = read xs pivot := by rw [read_window hp', hp]

theorem equal_pivot_minimum {xs : List Nat} {lo hi pivot : Nat}
    (_hlo : 0 < lo) (hplo : lo ≤ pivot) (hphi : pivot < hi)
    (hlower : ∀ k, lo ≤ k → k < hi → read xs (lo - 1) ≤ read xs k)
    (hnot : ¬ read xs (lo - 1) < read xs pivot) :
    read xs pivot = read xs (lo - 1) ∧
      ∀ k, lo ≤ k → k < hi → read xs pivot ≤ read xs k := by
  have heq : read xs pivot = read xs (lo - 1) := by
    have := hlower pivot hplo hphi
    omega
  exact ⟨heq, heq.symm ▸ hlower⟩

theorem partition_equal_continue {ys : List Nat} {lo split hi value : Nat}
    (hl : lo < split) (hh : split ≤ hi)
    (heq : ∀ k, lo ≤ k → k < split → read ys k = value)
    (hgt : ∀ k, split ≤ k → k < hi → value < read ys k) :
    hi - split < hi - lo ∧ 0 < split ∧
      ∀ k, split ≤ k → k < hi → read ys (split - 1) ≤ read ys k := by
  refine ⟨by omega, by omega, ?_⟩
  intro k hks hkh
  rw [heq (split - 1) (by omega) (by omega)]
  exact Nat.le_of_lt (hgt k hks hkh)

private theorem sorted_window_of_reads {xs : List Nat} {lo hi : Nat}
    (h : ∀ i j, lo ≤ i → i < j → j < hi → read xs i ≤ read xs j) :
    ((xs.drop lo).take (hi - lo)).Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hilt hjlt hij
  have hlen := List.length_take_le (hi - lo) (xs.drop lo)
  rw [← read_eq_getElem hilt, ← read_eq_getElem hjlt, read_window (by omega),
    read_window (by omega)]
  exact h (lo + i) (lo + j) (by omega) (by omega) (by omega)

private theorem sorted_window_reads {xs : List Nat} {lo hi : Nat}
    (hfits : hi ≤ xs.length) (h : ((xs.drop lo).take (hi - lo)).Pairwise (· ≤ ·))
    {i j : Nat} (hil : lo ≤ i) (hij : i < j) (hjh : j < hi) : read xs i ≤ read xs j := by
  have hlen := window_length (lo := lo) hfits
  have hidx : i - lo < ((xs.drop lo).take (hi - lo)).length := by omega
  have hjdx : j - lo < ((xs.drop lo).take (hi - lo)).length := by omega
  have hreads := List.pairwise_iff_getElem.mp h (i - lo) (j - lo) hidx hjdx (by omega)
  rw [← read_eq_getElem hidx, ← read_eq_getElem hjdx, read_window (by omega),
    read_window (by omega), show lo + (i - lo) = i by omega,
    show lo + (j - lo) = j by omega] at hreads
  exact hreads

/-- The second recursive call leaves the first call's sorted window intact. -/
theorem frame_preserves_sorted_disjoint {xs ys : List Nat} {lo hi a b : Nat}
    (h : Frame xs ys a b) (hdisjoint : hi ≤ a ∨ b ≤ lo) (hfits : hi ≤ xs.length)
    (hsorted : ((xs.drop lo).take (hi - lo)).Pairwise (· ≤ ·)) :
    ((ys.drop lo).take (hi - lo)).Pairwise (· ≤ ·) := by
  apply sorted_window_of_reads
  intro i j hil hij hjh
  have hsame k (hkl : lo ≤ k) (hkh : k < hi) : read ys k = read xs k := by
    rcases hdisjoint with hbefore | hafter
    · exact frame_read_before h (by omega)
    · exact frame_read_after h (by omega)
  rw [hsame i hil (by omega), hsame j (by omega) hjh]
  exact sorted_window_reads hfits hsorted hil hij hjh

theorem partition_equal_reassemble {ys zs : List Nat} {lo split hi value : Nat}
    (hfits : hi ≤ ys.length)
    (heq : ∀ k, lo ≤ k → k < split → read ys k = value)
    (hgt : ∀ k, split ≤ k → k < hi → value < read ys k)
    (h : Frame ys zs split hi) (hsorted : ((zs.drop split).take (hi - split)).Pairwise (· ≤ ·)) :
    ((zs.drop lo).take (hi - lo)).Pairwise (· ≤ ·) := by
  have heq' k (hkl : lo ≤ k) (hks : k < split) := (frame_read_before h hks).trans (heq k hkl hks)
  have hgt' := window_perm_preserves h hgt
  apply sorted_window_of_reads
  intro i j hil hij hjh
  by_cases hjs : j < split
  · rw [heq' i hil (by omega), heq' j (by omega) hjs]
    exact Nat.le_refl _
  · by_cases his : i < split
    · rw [heq' i hil his]
      exact Nat.le_of_lt (hgt' j (by omega) hjh)
    · exact sorted_window_reads (by rw [h.1]; exact hfits) hsorted (by omega) hij hjh

theorem partition_shrinks {lo mid hi : Nat} (hl : lo ≤ mid) (hh : mid < hi) :
    mid - lo < hi - lo ∧ hi - (mid + 1) < hi - lo := by omega

theorem partition_left_lower {xs ys : List Nat} {lo mid hi : Nat}
    (hlo : 0 < lo) (hm : mid ≤ hi)
    (hlower : ∀ k, lo ≤ k → k < hi → read xs (lo - 1) ≤ read xs k)
    (h : Frame xs ys lo hi) :
    ∀ k, lo ≤ k → k < mid → read ys (lo - 1) ≤ read ys k := by
  intro k hkl hkm
  exact (window_perm_preserves_lower hlo hlower h).2 k hkl (by omega)

theorem partition_right_lower {ys : List Nat} {mid hi : Nat}
    (hright : ∀ k, mid + 1 ≤ k → k < hi → read ys mid ≤ read ys k) :
    0 < mid + 1 ∧ ∀ k, mid + 1 ≤ k → k < hi → read ys (mid + 1 - 1) ≤ read ys k := by
  exact ⟨by omega, by simpa using hright⟩

theorem partition_sort_left {ys zs : List Nat} {lo mid hi : Nat}
    (hleft : ∀ k, lo ≤ k → k < mid → read ys k < read ys mid)
    (hright : ∀ k, mid + 1 ≤ k → k < hi → read ys mid ≤ read ys k)
    (h : Frame ys zs lo mid) :
    read zs mid = read ys mid ∧
      (∀ k, mid + 1 ≤ k → read zs k = read ys k) ∧
      (∀ k, mid + 1 ≤ k → k < hi → read zs mid ≤ read zs k) ∧
      (∀ k, lo ≤ k → k < mid → read zs k < read zs mid) := by
  have hp := frame_read_after h (Nat.le_refl mid)
  have hsame k (hk : mid + 1 ≤ k) := frame_read_after h (k := k) (by omega)
  refine ⟨hp, hsame, ?_, ?_⟩
  · intro k hkm hkh
    rw [hp, hsame k hkm]
    exact hright k hkm hkh
  · rw [hp]
    exact window_perm_preserves (p := fun v => v < read ys mid) h hleft

theorem partition_sort_right {ys zs : List Nat} {lo mid hi : Nat}
    (hleft : ∀ k, lo ≤ k → k < mid → read ys k < read ys mid)
    (hright : ∀ k, mid + 1 ≤ k → k < hi → read ys mid ≤ read ys k)
    (h : Frame ys zs (mid + 1) hi) :
    read zs mid = read ys mid ∧
      (∀ k, k < mid + 1 → read zs k = read ys k) ∧
      (∀ k, lo ≤ k → k < mid → read zs k < read zs mid) ∧
      (∀ k, mid + 1 ≤ k → k < hi → read zs mid ≤ read zs k) := by
  have hp := frame_read_before h (k := mid) (by omega)
  refine ⟨hp, fun _ hk => frame_read_before h hk, ?_, ?_⟩
  · intro k hkl hkm
    rw [hp, frame_read_before h (k := k) (by omega)]
    exact hleft k hkl hkm
  · rw [hp]
    exact window_perm_preserves (p := fun v => read ys mid ≤ v) h hright

theorem sorted_across_pivot {ws : List Nat} {lo mid hi : Nat}
    (_hl : lo ≤ mid) (hh : mid < hi) (hfits : hi ≤ ws.length)
    (hsleft : ((ws.drop lo).take (mid - lo)).Pairwise (· ≤ ·))
    (hsright : ((ws.drop (mid + 1)).take (hi - (mid + 1))).Pairwise (· ≤ ·))
    (hleft : ∀ k, lo ≤ k → k < mid → read ws k ≤ read ws mid)
    (hright : ∀ k, mid + 1 ≤ k → k < hi → read ws mid ≤ read ws k) :
    ((ws.drop lo).take (hi - lo)).Pairwise (· ≤ ·) := by
  apply sorted_window_of_reads
  intro i j hil hij hjh
  by_cases hjm : j < mid
  · exact sorted_window_reads (by omega) hsleft hil hij hjm
  · by_cases him : mid < i
    · exact sorted_window_reads hfits hsright (by omega) hij hjh
    · have hiPivot : read ws i ≤ read ws mid := by
        by_cases heq : i = mid
        · simp [heq]
        · exact hleft i hil (by omega)
      have hjPivot : read ws mid ≤ read ws j := by
        by_cases heq : j = mid
        · simp [heq]
        · exact hright j (by omega) hjh
      exact Nat.le_trans hiPivot hjPivot

/-- `rightLen` includes the pivot for Go's balance test, but not for recursion. -/
theorem balance_lengths {xs : List Nat} {lo mid hi intLimit : Nat}
    (hl : lo ≤ mid) (hh : mid < hi) (hfits : hi ≤ xs.length)
    (hlimit : 2 * xs.length < intLimit) :
    let leftLen := mid - lo
    let rightLen := hi - mid
    let length := hi - lo
    let balanceThreshold := length / 8
    leftLen + rightLen = length ∧ hi - (mid + 1) = rightLen - 1 ∧
      0 < rightLen ∧ balanceThreshold ≤ length ∧
      mid + 1 < intLimit ∧ leftLen < intLimit ∧ rightLen < intLimit ∧
      length < intLimit ∧ balanceThreshold < intLimit := by
  dsimp
  omega

end M4.PdqSort
