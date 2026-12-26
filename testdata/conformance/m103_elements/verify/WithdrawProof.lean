import Contract

private theorem wrap {x : Int} (low : 0 ≤ x) (high : x < 2147483648) :
    (BitVec.ofInt 64 x).toInt = x ∧ (BitVec.ofInt 32 x).toInt = x := by
  simp only [BitVec.toInt_ofInt]
  constructor <;> exact Int.bmod_eq_of_le (by omega) (by omega)

theorem proved : Contract := by
  intro accounts log i n balance moves low found small first last
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp found
  have here : 0 ≤ i ∧ i < accounts.length := by omega
  have count := wrap (x := log + 1) (by omega) (by omega)
  have order : 1 + log = log + 1 := by omega
  by_cases negative : n < 0
  · have no : ¬ (0 ≤ n ∧ n ≤ balance) := by omega
    simp only [implementation, Callee0.implementation, Vergo.Outcome.bind, here, and_self, if_true, negative, no, if_false,
      count, order, Bool.false_eq_true]
  · by_cases enough : n ≤ balance
    · have yes : 0 ≤ n ∧ n ≤ balance := by omega
      have over : ¬ n > balance := by omega
      simp only [implementation, Callee0.implementation, Vergo.Outcome.bind, here, and_self, if_true, negative, if_false,
        found, Option.getD_some, over, yes, wrap (x := balance - n) (by omega) (by omega)]
    · have no : ¬ (0 ≤ n ∧ n ≤ balance) := by omega
      have over : n > balance := by omega
      simp only [implementation, Callee0.implementation, Vergo.Outcome.bind, here, and_self, if_true, negative, if_false,
        found, Option.getD_some, over, no, count, order, Bool.false_eq_true]
