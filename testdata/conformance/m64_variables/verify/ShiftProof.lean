import Contract

theorem proved : Contract := by
  intro l by_
  simp only [implementation]
  generalize (BitVec.ofInt 8 (l + by_)).toInt = key
  by_cases a : key = -1
  · subst a; rfl
  by_cases b : key = 0
  · subst b; rfl
  by_cases c : key = 1
  · subst c; rfl
  rw [if_neg a, if_neg b, if_neg c]
  split <;> first | contradiction | rfl
