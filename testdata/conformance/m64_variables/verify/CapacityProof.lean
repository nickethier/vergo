import Contract

theorem proved : Contract := by
  intro least
  by_cases a : least ≤ 1 <;> by_cases b : least ≤ 20 <;> by_cases c : least ≤ 300 <;>
    first
    | omega
    | simp [implementation, entry, run, step, a, b, c]
