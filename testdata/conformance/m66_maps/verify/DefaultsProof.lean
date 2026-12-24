import Contract

theorem proved : Contract := by
  refine ⟨?_, ?_, ?_⟩
  · intro value; rfl
  · intro value; rfl
  · intro key value a b
    have a' : (([68, 69, 86] : List (BitVec 8)) == key) = false := by simpa using Ne.symm a
    have b' : (([80, 79, 82, 84] : List (BitVec 8)) == key) = false := by simpa using Ne.symm b
    simp only [implementation, Callee0.implementation, List.lookup, a', b']
    rfl
