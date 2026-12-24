import Contract

theorem proved : Contract := by
  constructor
  · rfl
  · intro b rest h
    have ascii : b < 128#8 := h
    have word : (b.toNat : Int).bmod 4294967296 = b.toNat := by
      have small : b.toNat < 256 := b.isLt
      rw [Int.bmod_def]
      split <;> omega
    simp [implementation, Callee0.implementation, Vergo.Outcome.bind, ascii, word]
