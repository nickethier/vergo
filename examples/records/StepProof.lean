import Contract

theorem oneStep : OneStep := by
  intro s p cost
  cases frozen : s.f_Frozen <;> cases enabled : p.f_Enabled <;>
    simp [implementation, Callee0.implementation, frozen, enabled]
  by_cases allowed : cost ≤ p.f_Limit
  · by_cases affordable : cost ≤ s.f_Remaining
    · simp [allowed, affordable, BitVec.not_lt.mpr affordable]
    · simp [allowed, affordable]
  · simp [allowed]

open GoRecords

theorem preserve (start s : State) (l : Ledger) (e : Request)
    (h : Balanced start s l) :
    Balanced start (step s e) (account start l e) := by
  obtain ⟨balance, count, frozen⟩ := h
  have affordable : l.spent + e.2.toNat ≤ start.f_Remaining.toNat ↔
      e.2 ≤ s.f_Remaining := by
    rw [BitVec.le_def]
    omega
  have rule := oneStep s e.1 e.2
  simp only [step, account, affordable, ← frozen, ← BitVec.le_def]
  split <;> rename_i decision
  · simp only [if_pos decision] at rule
    obtain ⟨debit, increment, unchanged⟩ := rule
    have within := affordable.mpr decision.2.2.2
    unfold Balanced
    rw [debit, BitVec.toNat_sub_of_le decision.2.2.2, increment, count,
        unchanged, frozen, BitVec.ofNat_add, BitVec.add_assoc]
    exact ⟨by dsimp; omega, rfl, rfl⟩
  · simp only [if_neg decision] at rule
    rw [rule]
    exact ⟨balance, count, frozen⟩

theorem proved : Contract := by
  refine ⟨oneStep, ?_⟩
  intro start events
  apply Vergo.Trace.related _ (preserve start)
  simp [Balanced]
