import Contract

private theorem wrap64 {x : Int} (low : -2^31 ≤ x) (high : x < 2^31) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem wrap32 {x : Int} (low : -2^31 ≤ x) (high : x < 2^31) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem visits (tags : List GoRecords.Tag) (bound : tags.length < 2147483648)
    (fuel i : Nat) (last : GoRecords.TagPointer) (inside : i ≤ tags.length) (enough : tags.length - i < fuel)
    (member : last.f_NonNil = true → last.f_Value ∈ tags)
    (most : ∀ t ∈ tags.take i, last.f_NonNil = true ∧ t.f_Order ≤ last.f_Value.f_Order) :
    ∃ r, run tags fuel last (i - 1) tags.length = .done r ∧
      (r.f_NonNil = true → r.f_Value ∈ tags) ∧
      ∀ t ∈ tags, r.f_NonNil = true ∧ t.f_Order ≤ r.f_Value.f_Order := by
  induction fuel generalizing i last with
  | zero => omega
  | succ f ih =>
    rw [run, step]
    rw [show (1 : Int) + (i - 1) = i by omega]
    first
      | rw [wrap64 (x := i) (by omega) (by omega)]
      | rw [wrap32 (x := i) (by omega) (by omega)]
    by_cases more : i < tags.length
    · have next := fun last => ih (i + 1) last more (by omega)
      simp only [List.take_succ_eq_append_getElem more, List.mem_append, List.mem_singleton] at next
      by_cases keep : last.f_NonNil = true ∧ ¬ tags[i].f_Order ≥ last.f_Value.f_Order
      · have := next last member (by
          intro t h
          rcases h with h | rfl
          · exact most t h
          · exact ⟨keep.1, by omega⟩)
        simpa [more, keep.1, keep.2] using this
      · have := next ⟨true, tags[i]⟩ (fun _ => List.getElem_mem more) (by
          intro t h
          rcases h with h | rfl
          · have old := most t h
            have later : tags[i].f_Order ≥ last.f_Value.f_Order := Classical.byContradiction fun less => keep ⟨old.1, less⟩
            exact ⟨rfl, Int.le_trans old.2 later⟩
          · exact ⟨rfl, Int.le_refl _⟩)
        by_cases set : last.f_NonNil = true
        · have later : tags[i].f_Order ≥ last.f_Value.f_Order := Classical.byContradiction fun less => keep ⟨set, less⟩
          simpa [more, set, later] using this
        · simpa [more, set] using this
    · refine ⟨last, by simp [more], member, ?_⟩
      rwa [List.take_of_length_le (Nat.le_of_not_lt more)] at most

theorem proved : Contract := by
  intro tags fuel enough bound
  simpa [implementation, entry] using
    visits tags bound fuel 0 _ (Nat.zero_le _) (by omega) (by simp) (by simp)
