import Contract

-- The two targets need different facts.
set_option linter.unusedSimpArgs false in
theorem proved : Contract := by
  have first : (min (max 0 (-1)) 2147483648 : Int).bmod 4294967296 = 0 := by decide
  refine ⟨fun a b y rest => ?_, fun a b => ?_⟩
  · have more : ¬ ((rest.length : Int) + 1 + 1 + 1 ≤ 0) := by omega
    have enough : ¬ ((rest.length : Int) + 1 + 1 + 1 < 3) := by omega
    have within : (3 : Int) ≤ rest.length + 1 + 1 + 1 := by omega
    have some : (0 : Int) ≤ rest.length + 1 + 1 + 1 := by omega
    have all : (rest.length + 1 + 1 + 1 : Int).toNat = rest.length + 3 := by omega
    have whole : List.take (rest.length + 3) (a :: b :: y :: rest) = a :: b :: y :: rest :=
      List.take_of_length_le (by simp)
    have same : max ((rest.length : Int) + 1 + 1 + 1) 0 = rest.length + 1 + 1 + 1 := by omega
    simp [implementation, Callee0.implementation, Callee1.implementation, Callee2.implementation,
      Callee2.Callee0.implementation, Vergo.Outcome.bind, more, enough, within, some, all, whole, same, first]
    exact BitVec.or_comm _ _
  · simp [implementation, Callee0.implementation, Callee1.implementation, Vergo.Outcome.bind, first]
