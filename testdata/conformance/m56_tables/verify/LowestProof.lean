import Contract

set_option maxRecDepth 10000 in
private theorem table : ∀ i : Fin 256, (Callee0.byteTable0[i.val]?).getD 0 < 64 := by decide

set_option maxRecDepth 10000 in
private theorem size : Callee0.byteTable0.length = 256 := by decide

private theorem small (i : Nat) : (Callee0.byteTable0[i]?).getD 0 < 64 := by
  by_cases h : i < 256
  · exact table ⟨i, h⟩
  · rw [List.getElem?_eq_none (by rw [size]; exact Nat.le_of_not_lt h)]
    exact (by decide : 0 < 64)

theorem proved : Contract := by
  intro x
  split
  · subst x; rfl
  · rename_i h
    simp only [implementation, Callee0.implementation, if_neg h]
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (small _)⟩
