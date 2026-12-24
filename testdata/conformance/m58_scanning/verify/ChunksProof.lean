import Contract

private theorem stuck (s : List (BitVec 8)) (h : s ≠ []) (fuel : Nat) (count : Int) :
    run s 0 fuel s count = .exhausted := by
  induction fuel generalizing count with
  | zero => rfl
  | succ f ih => simp [run, step, h, ih]

theorem proved : Contract := by
  intro s n fuel h
  constructor
  · intro negative
    simp [implementation, entry, run, step, h, show ¬ 0 ≤ n by omega]
  · intro zero
    subst n
    simp [implementation, entry, stuck s h]
