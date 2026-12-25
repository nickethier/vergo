import Contract

-- Each width uses its own lemma about the sum.
set_option linter.unusedSimpArgs false

theorem proved : Contract := by
  intro count hour low high
  have wrap32 : (BitVec.ofInt 32 (1 + count)).toInt = count + 1 := by
    simp only [BitVec.toInt_ofInt, Int.bmod]; omega
  have wrap64 : (BitVec.ofInt 64 (1 + count)).toInt = count + 1 := by
    simp only [BitVec.toInt_ofInt, Int.bmod]; omega
  simp only [implementation, Callee0.implementation, Callee1.implementation, wrap32, wrap64]
  by_cases closed : 22 ≤ hour <;> by_cases full : 40 ≤ count <;> by_cases late : 20 ≤ hour <;>
    simp [closed, full, late]
