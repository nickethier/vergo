import Contract

theorem proved : Contract := by
  intro x m
  unfold implementation
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_xor, BitVec.getElem_not]
  cases x[i] <;> cases m[i] <;> rfl
