import Contract

theorem allow (l : GoRecords.Limiter) (n : BitVec 64) (fits : l.f_used ≤ l.f_max) :
    Callee0.implementation l n =
      if n ≤ l.f_max - l.f_used then (true, { l with f_used := l.f_used + n }) else (false, l) := by
  simp only [Callee0.implementation]
  grind

theorem proved : Contract := by
  intro l n fits
  have a := l.f_max.isLt
  have free := BitVec.toNat_sub_of_le fits
  have room : n ≤ l.f_max - l.f_used ↔ n.toNat ≤ l.f_max.toNat - l.f_used.toNat := by
    rw [BitVec.le_def, free]
  have most := BitVec.le_def.mp fits
  simp only [implementation]
  rw [allow l n fits]
  by_cases p : n ≤ l.f_max - l.f_used
  · have q := room.mp p
    have next : (l.f_used + n).toNat = l.f_used.toNat + n.toNat := by
      rw [BitVec.toNat_add]; omega
    have fits' : l.f_used + n ≤ l.f_max := by rw [BitVec.le_def]; omega
    have again : n ≤ l.f_max - (l.f_used + n) ↔ 2 * n.toNat ≤ l.f_max.toNat - l.f_used.toNat := by
      rw [BitVec.le_def, BitVec.toNat_sub_of_le fits']; omega
    rw [if_pos p, allow _ n fits']
    by_cases r : 2 * n.toNat ≤ l.f_max.toNat - l.f_used.toNat
    · simp only [again.mpr r, r, ↓reduceIte, Prod.mk.injEq, and_true]
      bv_omega
    · simp only [mt again.mp r, r, q, ↓reduceIte, Prod.mk.injEq, and_true]
      bv_omega
  · have q := mt room.mpr p
    rw [if_neg p, allow l n fits, if_neg p, if_neg (by omega), if_neg q]
    simp
