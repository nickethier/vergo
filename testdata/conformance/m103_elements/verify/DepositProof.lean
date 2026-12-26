import Contract

private theorem wrap {x : Int} (low : -2147483648 ≤ x) (high : x < 2147483648) :
    (BitVec.ofInt 64 x).toInt = x ∧ (BitVec.ofInt 32 x).toInt = x := by
  simp only [BitVec.toInt_ofInt]
  constructor <;> exact Int.bmod_eq_of_le (by omega) (by omega)

theorem proved : Contract := by
  constructor
  · intro accounts log i n balance moves low found small large first last
    obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp found
    have here : 0 ≤ i ∧ i < accounts.length := by omega
    simp only [implementation, Callee0.implementation, Vergo.Outcome.bind, List.length_set, here, and_self, if_true,
      found, Option.getD_some, wrap small large, wrap (x := 1 + moves) (by omega) (by omega), List.set_set]
    simp [Int.add_comm]
  · intro b i n outside
    have gone : ¬ (0 ≤ i ∧ i < b.f_Accounts.length) := by omega
    simp only [implementation, Callee0.implementation, Vergo.Outcome.bind, gone, if_false]
