import Contract

private theorem append (b : GoRecords.NodePointer) : ∀ (a : GoRecords.NodePointer) (fuel : Nat), a.nodes < fuel →
    ∃ r, runRec fuel a b = .done r ∧ values r = values a ++ values b
  | .null, fuel + 1, _ => ⟨b, rfl, rfl⟩
  | .node val next, fuel + 1, enough => by
    simp only [GoRecords.NodePointer.nodes] at enough
    have ⟨r, ran, same⟩ := append b next fuel (by omega)
    refine ⟨.node val r, ?_, by simp [values, same]⟩
    simp [runRec, invoke, GoRecords.NodePointer.f_NonNil, GoRecords.NodePointer.f_Value, GoRecords.NodePointer.of, ran, ranSelf, Vergo.Run.bind]

theorem proved : Contract := fun a b fuel => append b a fuel
