import Contract

theorem proved : Contract := by
  intro n low high
  have parsed : Callee0.implementation [49, 104, 51, 48, 109] 10 = .done 5400000000000 false := by decide +kernel
  have sum : (BitVec.ofInt 64 (n + 5400000000000)).toInt = n + 5400000000000 := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  simp only [implementation, parsed, ran0, Vergo.Run.bind]
  simp [sum]
