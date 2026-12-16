import Contract

theorem proved : Contract := by
  intro k n fuel
  suffices ∀ (i : BitVec 8) (a : BitVec 16), i.toNat ≤ n.toNat →
      run k n fuel i a =
        if fuel ≤ n.toNat - i.toNat then .exhausted
        else .done (a + (if [255] = k then BitVec.ofNat 16 (n.toNat-i.toNat) else 0)) by
    simpa [implementation, entry, eq_comm] using this 0 0 (by simp)
  induction fuel with
  | zero => simp [run]
  | succ f ih =>
    intro i a bound
    rw [run, step]
    by_cases h : i < n
    · have lt : i.toNat < n.toNat := h
      have next : (i+1).toNat = i.toNat+1 := by
        rw [BitVec.toNat_add]
        change (i.toNat + 1) % 256 = i.toNat + 1
        omega
      have le : (i+1).toNat ≤ n.toNat := by omega
      have rest : n.toNat-i.toNat = 1+(n.toNat-(i+1).toNat) := by omega
      rw [if_pos h]
      by_cases hit : [255] = k <;> simp only [hit, ↓reduceIte] <;>
        rw [ih _ _ le, rest] <;> simp only [hit, ↓reduceIte, Nat.add_comm 1, Nat.succ_le_succ_iff]
      rw [Nat.add_comm _ 1, BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    · have done : i.toNat = n.toNat := by
        change ¬i.toNat < n.toNat at h
        omega
      simp [h, done]
