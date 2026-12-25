import Contract

private theorem index (k : Nat) (bound : k < 2147483647) :
    (BitVec.ofNat 64 k).toInt = k ∧ (BitVec.ofNat 32 k).toInt = k := by
  constructor <;> (simp only [BitVec.toInt_ofNat', Nat.reducePow]; exact Int.bmod_eq_of_le (by omega) (by omega))

theorem proved : Contract := by
  intro items old n bound
  have nonempty : ¬ ((items.length : Int) + 1 = 0) := by omega
  have inside : (items.length : Int) < items.length + 1 := by omega
  have upto : (items.length : Int) ≤ items.length + 1 := by omega
  simp [implementation, Callee0.implementation, Callee1.implementation, Vergo.Outcome.bind,
    index items.length bound, nonempty, inside, upto]
