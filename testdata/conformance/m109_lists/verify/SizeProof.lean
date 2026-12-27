import Contract

private theorem wrap64 {x : Int} (low : 0 ≤ x) (high : x < 2^31) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem wrap32 {x : Int} (low : 0 ≤ x) (high : x < 2^31) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem size : ∀ (t : GoRecords.TreePointer) (fuel : Nat), t.nodes < fuel → t.nodes < 2147483648 →
    runRec fuel t = .done t.nodes
  | .null, fuel + 1, _, _ => rfl
  | .node key left right, fuel + 1, enough, bound => by
    simp only [GoRecords.TreePointer.nodes] at enough bound ⊢
    have l := size left fuel (by omega) (by omega)
    have r := size right fuel (by omega) (by omega)
    simp only [runRec, invoke, GoRecords.TreePointer.f_NonNil, GoRecords.TreePointer.f_Value, l, r, ranSelf, Vergo.Run.bind]
    first
      | rw [wrap64 (x := 1 + (left.nodes : Int)) (by omega) (by omega), wrap64 (by omega) (by omega)]
      | rw [wrap32 (x := 1 + (left.nodes : Int)) (by omega) (by omega), wrap32 (by omega) (by omega)]
    simp

theorem proved : Contract := size
