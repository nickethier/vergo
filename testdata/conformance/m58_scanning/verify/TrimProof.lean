import Contract

private theorem visits (s : List (BitVec 8)) (fuel : Nat) (r : List (BitVec 8)) (h : r.length < fuel) :
    run s fuel r = .done (r.dropWhile (fun b => b = 32)) := by
  induction fuel generalizing r with
  | zero => omega
  | succ f ih =>
    cases r with
    | nil => simp [run, step]
    | cons b rest =>
      by_cases space : b = 32#8
      · subst b
        have next := ih rest (by simpa using h)
        have some : (0 : Int) < rest.length + 1 := by omega
        have enough : (1 : Int) ≤ rest.length + 1 := by omega
        simp [run, step, next, some, enough]
      · have some : (0 : Int) < rest.length + 1 := by omega
        simp [run, step, space, some]

theorem proved : Contract := by
  intro s fuel h
  exact visits s fuel s h
