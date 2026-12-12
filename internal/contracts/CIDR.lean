import IPv6Mask

namespace CIDR

/-- The `bits` most significant bits of two addresses are equal. -/
def SamePrefix {w : Nat} (bits : Nat) (x y : BitVec w) : Prop :=
  ∀ i : Fin w, w - bits ≤ i.val → x.getLsbD i.val = y.getLsbD i.val

/-- Two same-family prefixes share an address exactly when their common high bits agree. -/
theorem samePrefix_intersects {w : Nat} (m n : Nat) (x y : BitVec w) :
    (∃ z, SamePrefix m x z ∧ SamePrefix n y z) ↔ SamePrefix (min m n) x y := by
  constructor
  · rintro ⟨z, hx, hy⟩ i hi
    have hxm := Nat.le_trans (Nat.sub_le_sub_left (Nat.min_le_left m n) w) hi
    have hyn := Nat.le_trans (Nat.sub_le_sub_left (Nat.min_le_right m n) w) hi
    exact (hx i hxm).trans (hy i hyn).symm
  · intro h
    rcases Nat.le_total m n with hmn | hnm
    · exact ⟨y, by simpa [Nat.min_eq_left hmn] using h, fun _ _ => rfl⟩
    · refine ⟨x, fun _ _ => rfl, ?_⟩
      rw [Nat.min_eq_right hnm] at h
      exact fun i hi => (h i hi).symm

theorem masked_eq (n : Nat) (x y : BitVec 128) :
    x &&& IPv6Mask.topMask n = y &&& IPv6Mask.topMask n ↔ SamePrefix n x y := by
  rw [BitVec.eq_of_getLsbD_eq_iff]
  constructor
  · intro h i hi
    have hb := h i.val i.isLt
    simpa only [BitVec.getLsbD_and, IPv6Mask.getLsbD_topMask n _ i.isLt,
      hi, decide_true, Bool.and_true] using hb
  · intro h i hi
    by_cases hr : 128 - n ≤ i
    · have hb := h ⟨i, hi⟩ hr
      simp [IPv6Mask.getLsbD_topMask n i hi, hr] at hb ⊢
      exact hb
    · simp [IPv6Mask.getLsbD_topMask n i hi, hr]

end CIDR
