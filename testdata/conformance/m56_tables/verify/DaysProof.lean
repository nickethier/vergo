import Contract

private theorem table : ∀ i : Fin 12, ∃ days, implementation (i.val : Int) = .done days ∧ 28 ≤ days ∧ days ≤ 31 := by
  intro i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => exact ⟨_, rfl, by decide, by decide⟩

theorem proved : Contract := by
  intro month
  split
  · rename_i h
    have same : ((month.toNat : Nat) : Int) = month := Int.toNat_of_nonneg h.1
    have found := table ⟨month.toNat, by omega⟩
    simpa only [same] using found
  · rename_i h
    exact if_neg h
