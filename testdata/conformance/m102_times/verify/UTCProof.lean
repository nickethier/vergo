import Contract

theorem proved : Contract := by
  intro q
  simp only [implementation, Callee0.implementation, Callee0.Callee0.implementation,
    Callee0.Callee0.Callee0.implementation]
  split
  · rename_i clock
    refine ⟨?_, fun none => absurd none clock⟩
    show (q.f_Now.f_wall &&& 1073741823#64) &&& 0x8000000000000000#64 = 0#64
    rw [BitVec.and_assoc]
    have apart : 1073741823#64 &&& 0x8000000000000000#64 = 0#64 := by decide
    rw [apart, BitVec.and_zero]
  · rename_i none
    exact ⟨Decidable.not_not.mp none, fun _ => rfl⟩
