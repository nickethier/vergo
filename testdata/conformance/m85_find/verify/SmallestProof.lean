import Contract

private theorem wrap64 {x : Int} (low : -2^31 ≤ x) (high : x < 2^31) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem wrap32 {x : Int} (low : -2^31 ≤ x) (high : x < 2^31) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem visits (ps : List GoRecords.«Int64Pointer») (bound : ps.length < 2147483648)
    (fuel i : Nat) (best : GoRecords.«Int64Pointer») (inside : i ≤ ps.length) (enough : ps.length - i < fuel)
    (member : best.f_NonNil = true → best ∈ ps)
    (least : ∀ p ∈ ps.take i, p.f_NonNil = true → best.f_NonNil = true ∧ best.f_Value ≤ p.f_Value) :
    ∃ r, run ps fuel best (i - 1) ps.length = .done r ∧
      (r.f_NonNil = true → r ∈ ps) ∧
      ∀ p ∈ ps, p.f_NonNil = true → r.f_NonNil = true ∧ r.f_Value ≤ p.f_Value := by
  induction fuel generalizing i best with
  | zero => omega
  | succ f ih =>
    rw [run, step]
    rw [show (1 : Int) + (i - 1) = i by omega]
    first
      | rw [wrap64 (x := i) (by omega) (by omega)]
      | rw [wrap32 (x := i) (by omega) (by omega)]
    by_cases more : i < ps.length
    · have next := fun best => ih (i + 1) best more (by omega)
      simp only [List.take_succ_eq_append_getElem more, List.mem_append, List.mem_singleton] at next
      by_cases better : ps[i].f_NonNil = true ∧ (best.f_NonNil = true → ps[i].f_Value < best.f_Value)
      · have := next ps[i] (fun _ => List.getElem_mem more) (by
          intro p h set
          rcases h with h | rfl
          · have old := least p h set
            exact ⟨better.1, Int.le_trans (Int.le_of_lt (better.2 old.1)) old.2⟩
          · exact ⟨set, Int.le_refl _⟩)
        by_cases old : best.f_NonNil = true
        · simpa [more, better.1, old, better.2 old] using this
        · simpa [more, better.1, old] using this
      · have := next best member (by
          intro p h set
          rcases h with h | rfl
          · exact least p h set
          · by_cases old : best.f_NonNil = true
            · exact ⟨old, Int.not_lt.mp fun less => better ⟨set, fun _ => less⟩⟩
            · exact absurd ⟨set, fun h => absurd h old⟩ better)
        by_cases set : ps[i].f_NonNil = true
        · have old : best.f_NonNil = true := Classical.byContradiction fun h => better ⟨set, fun g => absurd g h⟩
          have less : ¬ ps[i].f_Value < best.f_Value := fun h => better ⟨set, fun _ => h⟩
          simpa [more, set, old, less] using this
        · simpa [more, set] using this
    · refine ⟨best, by simp [more], member, ?_⟩
      rwa [List.take_of_length_le (Nat.le_of_not_lt more)] at least

theorem proved : Contract := by
  intro ps fuel enough bound
  simpa [implementation, entry] using
    visits ps bound fuel 0 _ (Nat.zero_le _) (by omega) (by simp) (by simp)
