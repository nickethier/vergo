import Contract

private theorem wrap {x : Int} (low : -2147483648 ≤ x) (high : x < 2147483648) :
    (BitVec.ofInt 64 x).toInt = x ∧ (BitVec.ofInt 32 x).toInt = x := by
  simp only [BitVec.toInt_ofInt]
  constructor <;> exact Int.bmod_eq_of_le (by omega) (by omega)

theorem proved : Contract := by
  intro x y lowX highX lowY highY
  have a := wrap (x := x) (by omega) (by omega)
  have b := wrap (x := y) (by omega) (by omega)
  have c := wrap (x := x + y) (by omega) (by omega)
  simp [implementation, Callee0.implementation, Vergo.Outcome.bind, a, b, c]
