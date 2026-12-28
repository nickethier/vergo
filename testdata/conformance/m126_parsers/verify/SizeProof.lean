import Contract

-- The two targets need different facts.
set_option linter.unusedSimpArgs false in
theorem proved : Contract := by
  have first : (min (max 0 (-1)) 2147483648 : Int).bmod 4294967296 = 0 := by decide
  refine ⟨fun a b c d rest short => ?_, fun a b c => ?_, by decide⟩
  · have more : ¬ ((rest.length : Int) + 1 + 1 + 1 + 1 ≤ 0) := by omega
    have enough : ¬ ((rest.length : Int) + 1 + 1 + 1 + 1 < 4) := by omega
    have within : (4 : Int) ≤ rest.length + 1 + 1 + 1 + 1 := by omega
    have left : (rest.length : Int) + 1 + 1 + 1 + 1 - 4 = rest.length := by omega
    have fits : (rest.length : Int).bmod 18446744073709551616 = rest.length := by
      rw [Int.bmod_def]; omega
    have fits32 : (rest.length : Int).bmod 4294967296 = rest.length := by
      rw [Int.bmod_def]; omega
    have some : (0 : Int) ≤ rest.length + 1 + 1 + 1 + 1 := by omega
    have all : (rest.length + 1 + 1 + 1 + 1 : Int).toNat = rest.length + 4 := by omega
    have whole : List.take (rest.length + 4) (a :: b :: c :: d :: rest) = a :: b :: c :: d :: rest :=
      List.take_of_length_le (by simp)
    have same : max ((rest.length : Int) + 1 + 1 + 1 + 1) 0 = rest.length + 1 + 1 + 1 + 1 := by omega
    have number : (BitVec.ofNat 64 rest.length).toInt = rest.length := by
      rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofNat, Int.bmod_def]; omega
    have number32 : (BitVec.ofNat 32 rest.length).toInt = rest.length := by
      rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofNat, Int.bmod_def]; omega
    simp [implementation, Callee0.implementation, Callee1.implementation, Callee1.Callee0.implementation,
      Callee1.Callee1.implementation, Callee2.implementation, Vergo.Outcome.bind, more, enough, within,
      left, fits, fits32, first,
      some, all, whole, same, number, number32]
    refine ⟨?_, ?_⟩
    · rw [BitVec.or_comm, BitVec.or_comm (_ ||| _) (BitVec.setWidth 32 b <<< 16),
        BitVec.or_comm (BitVec.setWidth 32 d), BitVec.or_assoc, BitVec.or_assoc]
    omega
  · simp [implementation, Callee0.implementation, Callee1.implementation, Callee1.Callee0.implementation,
      Callee2.implementation, Vergo.Outcome.bind, first]
