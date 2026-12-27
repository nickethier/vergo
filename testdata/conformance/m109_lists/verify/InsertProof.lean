import Contract

private theorem insert (key : Int) : ∀ (t : GoRecords.TreePointer) (fuel : Nat), t.nodes < fuel →
    ∃ r, runRec fuel t key = .done r ∧ ∀ x, Has r x ↔ x = key ∨ Has t x
  | .null, fuel + 1, _ => ⟨_, rfl, by simp [Has, GoRecords.TreePointer.of]⟩
  | .node at_ left right, fuel + 1, enough => by
    simp only [GoRecords.TreePointer.nodes] at enough
    have ⟨l, ranLeft, hasLeft⟩ := insert key left fuel (by omega)
    have ⟨r, ranRight, hasRight⟩ := insert key right fuel (by omega)
    simp only [runRec, invoke, GoRecords.TreePointer.f_NonNil, GoRecords.TreePointer.f_Value, GoRecords.TreePointer.of,
      ranLeft, ranRight, ranSelf, Vergo.Run.bind]
    by_cases less : key < at_
    · refine ⟨.node at_ l right, by simp [less], fun x => ?_⟩
      simp only [Has, hasLeft]; grind
    by_cases more : key > at_
    · refine ⟨.node at_ left r, by simp [less, more], fun x => ?_⟩
      simp only [Has, hasRight]; grind
    · refine ⟨.node at_ left right, by simp [less, more], fun x => ?_⟩
      have : key = at_ := by omega
      simp only [Has]; grind

theorem proved : Contract := fun t key fuel => insert key t fuel
