import Contract

private theorem next (w i : Nat) (wide : 32 ≤ w) (small : i + 3 < 2147483648) :
    (BitVec.ofInt w (3 + (i : Int))).toInt = ((i + 3 : Nat) : Int) := by
  have large : 2 ^ 32 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) wide
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  omega

theorem proved : Contract := by
  intro s small
  simp only [implementation, Callee0.implementation, Callee0.Callee0.implementation]
  rcases Vergo.indexText_spec s [58, 47, 47] with ⟨none, missing⟩ | ⟨i, some, inside, _, _, clean, split⟩
  · refine ⟨s, [], false, ?_, missing, by simp⟩
    rw [none]
    rfl
  · simp only [List.length_cons, List.length_nil] at inside split
    refine ⟨s.take i, s.drop (i + 3), true, ?_, clean (by simp), by simpa using split⟩
    rw [some, next _ i (by decide) (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    have offset : ((i : Int) + 3).toNat = i + 3 := by omega
    simp [Vergo.Outcome.bind, offset]
