import Contract

theorem proved : Contract := by
  intro a b x y k
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases eq : a = b <;>
    cases k <;> simp_all [implementation, mapGet, erase] <;> split <;> simp_all
