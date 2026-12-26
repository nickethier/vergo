import Contract

private theorem wrap {x : Int} (low : -2147483648 ≤ x) (high : x < 2147483648) :
    (BitVec.ofInt 64 x).toInt = x ∧ (BitVec.ofInt 32 x).toInt = x := by
  simp only [BitVec.toInt_ofInt]
  constructor <;> exact Int.bmod_eq_of_le (by omega) (by omega)

theorem proved : Contract := by
  intro accounts log i balance moves low found small large
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp found
  have here : 0 ≤ i ∧ i < accounts.length := by omega
  refine ⟨accounts.set i.toNat ⟨balance - 1, moves⟩, ?_, ?_, ?_⟩
  · simp only [implementation, Callee0.implementation, Vergo.Outcome.bind, here, and_self, if_true, found, Option.getD_some,
      wrap (x := balance - 1) (by omega) (by omega)]
  · simp [inside]
  · intro j other
    simp [Ne.symm other]
