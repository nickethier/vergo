import Contract

private theorem visits (s : List (BitVec 8)) (n : Int) (fuel : Nat) (rest : List (BitVec 8))
    (c : Int) (last : List (BitVec 8)) (h : rest.length < fuel) :
    ∃ count, run s n fuel rest c last = .done count := by
  induction fuel generalizing rest c last with
  | zero => omega
  | succ f ih =>
    by_cases positive : n > 0
    · by_cases enough : (rest.length : Int) ≥ n
      · by_cases order : Callee0.implementation last ((rest.take n.toNat).drop (Int.toNat 0)) = true
        · have shorter : ((rest.take (Int.toNat (rest.length : Int))).drop n.toNat).length < f := by
            rw [List.length_drop, List.length_take]
            omega
          obtain ⟨count, result⟩ := ih _ (BitVec.ofInt _ (1 + c)).toInt ((rest.take n.toNat).drop (Int.toNat 0)) shorter
          refine ⟨count, ?_⟩
          rw [run, step, if_pos positive, if_pos enough, if_pos (by omega), if_pos order, if_pos (by omega), if_pos (by omega)]
          exact result
        · refine ⟨c, ?_⟩
          rw [run, step, if_pos positive, if_pos enough, if_pos (by omega), if_neg order]
      · exact ⟨c, by rw [run, step, if_pos positive, if_neg enough]⟩
    · exact ⟨c, by rw [run, step, if_neg positive]⟩

theorem proved : Contract := fun s n fuel h => visits s n fuel s 0 [] h
