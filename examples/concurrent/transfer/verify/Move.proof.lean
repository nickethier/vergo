import Contract

theorem proved : Contract := by
  intro p n ha hb hn
  have bounded : p.b ≤ 18446744073709551615 := by omega
  by_cases funds : p.a < n
  · simp [implementation, funds, Nat.not_le_of_gt funds, ha, hb]
  have enough := Nat.le_of_not_lt funds
  by_cases full : n > 18446744073709551615 - p.b
  · have overflow : ¬p.b + n < 2^64 := by omega
    simp [implementation, funds, bounded, full, overflow, ha, hb]
  have fit : p.b + n < 2^64 := by omega
  have nowrap : (p.b + n) % 18446744073709551616 = p.b + n :=
    Nat.mod_eq_of_lt fit
  simp [implementation, funds, bounded, full, enough, nowrap, fit]
  omega
