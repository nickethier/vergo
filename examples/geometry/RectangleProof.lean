import Contract

open GoRecords Machine

private def overlap (r s : Rectangle) : Rectangle :=
  ⟨⟨max s.f_Min.f_X r.f_Min.f_X, max s.f_Min.f_Y r.f_Min.f_Y⟩,
   ⟨min r.f_Max.f_X s.f_Max.f_X, min r.f_Max.f_Y s.f_Max.f_Y⟩⟩

private def hull (r s : Rectangle) : Rectangle :=
  ⟨⟨min r.f_Min.f_X s.f_Min.f_X, min r.f_Min.f_Y s.f_Min.f_Y⟩,
   ⟨max s.f_Max.f_X r.f_Max.f_X, max s.f_Max.f_Y r.f_Max.f_Y⟩⟩

private theorem sortCorners_wellFormed (r : Rectangle) : WellFormed (sortCorners r) :=
  ⟨Int.le_trans (Int.min_le_left ..) (Int.le_max_left ..),
   Int.le_trans (Int.min_le_left ..) (Int.le_max_left ..)⟩

private theorem sortCorners_eq_self (r : Rectangle) (h : WellFormed r) :
    sortCorners r = r := by
  simp only [sortCorners, Int.min_eq_left h.1, Int.max_eq_right h.1,
    Int.min_eq_left h.2, Int.max_eq_right h.2]

private theorem inside_not_empty {r : Rectangle} {p : Point} (h : Inside r p) :
    ¬ IsEmpty r := by
  unfold Inside at h
  unfold IsEmpty
  omega

private theorem min_inside {r : Rectangle} (h : ¬ IsEmpty r) : Inside r r.f_Min := by
  unfold IsEmpty at h
  unfold Inside
  omega

private theorem inside_wellFormed {r : Rectangle} {p : Point} (h : Inside r p) :
    WellFormed r := by
  unfold Inside at h
  unfold WellFormed
  omega

private theorem covers_empty {r outer : Rectangle} (h : IsEmpty r) : Covers outer r :=
  fun _ hp => (inside_not_empty hp h).elim

private theorem inside_overlap (r s : Rectangle) (p : Point) :
    Inside (overlap r s) p ↔ Inside r p ∧ Inside s p := by
  simp only [Inside, overlap, Int.max_le, Int.lt_min]
  omega

private theorem overlap_law (r s : Rectangle) :
    IntersectLaw r s (if IsEmpty (overlap r s) then zeroRectangle else overlap r s) := by
  unfold IntersectLaw
  split <;> rename_i empty
  · have zeroEmpty : IsEmpty zeroRectangle := Or.inl (by decide)
    refine ⟨⟨by decide, by decide⟩, ?_, fun _ => rfl⟩
    intro p
    exact ⟨fun hp => (inside_not_empty hp zeroEmpty).elim,
      fun hp => (inside_not_empty ((inside_overlap r s p).2 hp) empty).elim⟩
  · exact ⟨inside_wellFormed (min_inside empty), inside_overlap r s, fun h => (empty h).elim⟩

-- For a nonempty box, membership of its two extreme points determines its bounds.
private def Bounds (outer inner : Rectangle) : Prop :=
  outer.f_Min.f_X ≤ inner.f_Min.f_X ∧ inner.f_Max.f_X ≤ outer.f_Max.f_X ∧
  outer.f_Min.f_Y ≤ inner.f_Min.f_Y ∧ inner.f_Max.f_Y ≤ outer.f_Max.f_Y

private theorem covers_of_bounds {outer inner : Rectangle} (h : Bounds outer inner) :
    Covers outer inner := by
  intro p hp
  unfold Inside at *
  unfold Bounds at h
  omega

private theorem bounds_of_covers {outer inner : Rectangle} (h : Covers outer inner)
    (nonempty : ¬ IsEmpty inner) : Bounds outer inner := by
  let last : Point := ⟨inner.f_Max.f_X - 1, inner.f_Max.f_Y - 1⟩
  have lastInside : Inside inner last := by
    unfold IsEmpty at nonempty
    simp only [Inside, last]
    omega
  have firstBound := h _ (min_inside nonempty)
  have lastBound := h _ lastInside
  simp only [Inside, last] at firstBound lastBound
  unfold Bounds
  omega

private theorem hull_covers_left (r s : Rectangle) : Covers (hull r s) r :=
  covers_of_bounds ⟨Int.min_le_left .., Int.le_max_right .., Int.min_le_left .., Int.le_max_right ..⟩

private theorem hull_covers_right (r s : Rectangle) : Covers (hull r s) s :=
  covers_of_bounds ⟨Int.min_le_right .., Int.le_max_left .., Int.min_le_right .., Int.le_max_left ..⟩

private theorem hull_least {r s bound : Rectangle} (hr : ¬ IsEmpty r) (hs : ¬ IsEmpty s)
    (br : Covers bound r) (bs : Covers bound s) : Covers bound (hull r s) := by
  have ⟨rxlo, rxhi, rylo, ryhi⟩ := bounds_of_covers br hr
  have ⟨sxlo, sxhi, sylo, syhi⟩ := bounds_of_covers bs hs
  exact covers_of_bounds ⟨Int.le_min.mpr ⟨rxlo, sxlo⟩, Int.max_le.mpr ⟨sxhi, rxhi⟩,
    Int.le_min.mpr ⟨rylo, sylo⟩, Int.max_le.mpr ⟨syhi, ryhi⟩⟩

private theorem hull_law (r s : Rectangle) :
    UnionLaw r s (if IsEmpty r then s else if IsEmpty s then r else hull r s) := by
  by_cases hr : IsEmpty r
  · rw [if_pos hr]
    exact ⟨covers_empty hr, fun _ hp => hp, fun _ _ bs => bs,
      fun _ => rfl, fun h _ => (h hr).elim, fun _ wf => wf⟩
  by_cases hs : IsEmpty s
  · rw [if_neg hr, if_pos hs]
    exact ⟨fun _ hp => hp, covers_empty hs, fun _ br _ => br,
      fun h => (hr h).elim, fun _ _ => rfl, fun wf _ => wf⟩
  rw [if_neg hr, if_neg hs]
  exact ⟨hull_covers_left r s, hull_covers_right r s, fun _ => hull_least hr hs,
    fun h => (hr h).elim, fun _ h => (hs h).elim,
    fun _ _ => inside_wellFormed (hull_covers_left r s _ (min_inside hr))⟩

private theorem canon_eq (r : Rectangle) : T_Canon.implementation r = sortCorners r := by
  unfold T_Canon.implementation sortCorners
  simp only [Int.min_def, Int.max_def, ← Int.not_le]
  by_cases hx : r.f_Min.f_X ≤ r.f_Max.f_X <;>
    by_cases hy : r.f_Min.f_Y ≤ r.f_Max.f_Y <;> simp [hx, hy]

private theorem intersect_empty (r : Rectangle) :
    T_Intersect.Callee0.implementation r = decide (IsEmpty r) := by
  by_cases hx : r.f_Max.f_X ≤ r.f_Min.f_X <;>
    simp [T_Intersect.Callee0.implementation, IsEmpty, hx]

private theorem union_empty (r : Rectangle) :
    T_Union.Callee0.implementation r = decide (IsEmpty r) :=
  intersect_empty r

private theorem intersect_eq (r s : Rectangle) :
    T_Intersect.implementation r s =
      (if IsEmpty (overlap r s) then zeroRectangle else overlap r s) := by
  unfold T_Intersect.implementation overlap
  simp only [Int.min_def, Int.max_def, gt_iff_lt, ← Int.not_le]
  by_cases hxlo : s.f_Min.f_X ≤ r.f_Min.f_X <;>
    by_cases hylo : s.f_Min.f_Y ≤ r.f_Min.f_Y <;>
    by_cases hxhi : r.f_Max.f_X ≤ s.f_Max.f_X <;>
    by_cases hyhi : r.f_Max.f_Y ≤ s.f_Max.f_Y <;>
    simp [hxlo, hylo, hxhi, hyhi, intersect_empty, zeroRectangle]

private theorem union_eq (r s : Rectangle) :
    T_Union.implementation r s =
      (if IsEmpty r then s else if IsEmpty s then r else hull r s) := by
  unfold T_Union.implementation hull
  simp only [Int.min_def, Int.max_def, gt_iff_lt, ← Int.not_le, union_empty, decide_eq_true_eq]
  by_cases hxlo : r.f_Min.f_X ≤ s.f_Min.f_X <;>
    by_cases hylo : r.f_Min.f_Y ≤ s.f_Min.f_Y <;>
    by_cases hxhi : s.f_Max.f_X ≤ r.f_Max.f_X <;>
    by_cases hyhi : s.f_Max.f_Y ≤ r.f_Max.f_Y <;>
    simp [hxlo, hylo, hxhi, hyhi]

private theorem step_law (r : Rectangle) (e : Event) : StepLaw r e := by
  cases e with
  | on_Canon =>
    change CanonLaw r (T_Canon.implementation r)
    rw [canon_eq]
    refine ⟨rfl, sortCorners_wellFormed r, ?_⟩
    change T_Canon.implementation (sortCorners r) = sortCorners r
    rw [canon_eq]
    exact sortCorners_eq_self _ (sortCorners_wellFormed r)
  | on_Intersect s =>
    change IntersectLaw r s (T_Intersect.implementation r s)
    rw [intersect_eq]
    exact overlap_law r s
  | on_Union s =>
    change UnionLaw r s (T_Union.implementation r s)
    rw [union_eq]
    exact hull_law r s

theorem proved : Contract := by
  intro start events
  exact Vergo.Trace.allSteps (I := fun _ => True) trivial (fun _ _ _ => trivial)
    (fun r e _ => step_law r e) events
