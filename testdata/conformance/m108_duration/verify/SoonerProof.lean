import Contract

theorem proved : Contract := by
  intro n low high
  have parsed : Callee0.implementation [45, 49, 46, 53, 109, 115] 10 = .done (-1500000) false := by decide +kernel
  have sum : (BitVec.ofInt 64 (n + -1500000)).toInt = n - 1500000 := by
    rw [BitVec.toInt_ofInt, ← Int.sub_eq_add_neg]; exact Int.bmod_eq_of_le (by omega) (by omega)
  simp only [implementation, parsed, ran0, Vergo.Run.bind]
  simp [sum]
