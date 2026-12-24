import Contract

private theorem index (s : List (BitVec 8)) :
    Callee0.Callee0.Callee0.implementation s = Vergo.indexByte s 61 := by
  unfold Callee0.Callee0.Callee0.implementation
  split
  · rename_i same
    subst same
    rfl
  · rfl

private theorem next (w i : Nat) (wide : 32 ≤ w) (small : i < 2147483648 - 1) :
    (BitVec.ofInt w (1 + (i : Int))).toInt = ((i + 1 : Nat) : Int) := by
  have large : 2 ^ 32 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) wide
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  omega

theorem proved : Contract := by
  intro s small
  simp only [implementation, Callee0.implementation, Callee0.Callee0.implementation, index]
  rcases Vergo.indexByte_spec s 61 with ⟨none, missing⟩ | ⟨i, some, inside, _, clean, split⟩
  · refine ⟨s, [], false, ?_, missing, by simp⟩
    rw [none]
    rfl
  · refine ⟨s.take i, s.drop (i + 1), true, ?_, clean, by simpa using split⟩
    rw [some, next _ i (by decide) (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    simp [Vergo.Outcome.bind]
