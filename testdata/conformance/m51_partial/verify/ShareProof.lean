import Contract

theorem spare (l : GoRecords.Limiter) (n : BitVec 64) (fits : l.f_used ≤ l.f_max) (room : n ≤ l.f_max - l.f_used) :
    Callee1.implementation { l with f_used := l.f_used + n } = l.f_max - l.f_used - n := by
  have a := l.f_max.isLt
  have b := BitVec.toNat_sub_of_le fits
  simp only [Callee1.implementation, BitVec.le_def] at *
  rw [if_neg (by rw [gt_iff_lt, BitVec.lt_def, BitVec.toNat_add]; omega)]
  bv_omega

theorem allow (l : GoRecords.Limiter) (n : BitVec 64) (fits : l.f_used ≤ l.f_max) :
    Callee0.implementation l n =
      if n ≤ l.f_max - l.f_used then (true, { l with f_used := l.f_used + n }) else (false, l) := by
  simp only [Callee0.implementation]
  grind

theorem proved : Contract := by
  intro p n main other
  simp only [implementation]
  rw [allow _ n main, allow _ n other]
  by_cases a : n ≤ p.f_main.f_max - p.f_main.f_used
  · simp [a, spare _ n main a]
  · by_cases b : n ≤ p.f_spare.f_max - p.f_spare.f_used
    · simp [a, b, spare _ n other b]
    · simp [a, b]
