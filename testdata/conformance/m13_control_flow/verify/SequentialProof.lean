import Contract

private theorem lowBit (x : BitVec 8) : x &&& 1 = 0 ∨ x &&& 1 = 1 := by
  simp [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases x[0] <;> decide

theorem proved : Contract := by
  intro x a b extra
  let y := if a &&& 1 = 1 then x + 3 else x
  have h : implementation x a b 4 = .done (if b &&& 1 = 1 then y * 2 else y) := by
    rcases lowBit a with ha | ha <;> rcases lowBit b with hb | hb <;>
      simp at ha hb <;>
      simp [implementation, entry, run, step, y, ha, hb]
  exact (implementation_stable x a b 4 extra (by rw [h]; simp)).trans h
