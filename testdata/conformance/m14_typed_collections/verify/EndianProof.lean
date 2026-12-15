import Contract

private theorem assemble (a b : BitVec 8) :
  (BitVec.ofNat 16 a.toNat ||| BitVec.ofNat 16 b.toNat <<< (8 : Nat)) = (b ++ a) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  rw [BitVec.getLsbD_append]
  by_cases hi : i < 8
  · simp [h, hi]
  · simp [h, hi, BitVec.getLsbD_of_ge a i (by omega)]

theorem proved : Contract := by
  intro b
  match b with
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest =>
    unfold implementation
    simp only [List.length_cons]
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    first
    | exact congrArg Vergo.Outcome.done (assemble a b)
    | exact congrArg Vergo.Outcome.done (assemble b a)
