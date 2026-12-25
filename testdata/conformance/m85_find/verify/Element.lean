import Model

-- Element points to the first tag with the order, or returns nil.
def Contract : Prop :=
  ∀ (tags : List GoRecords.Tag) (order : Int) (fuel : Nat),
    tags.length < fuel → tags.length < 2147483648 →
    ∃ r, implementation tags order fuel = .done r ∧
      match tags.find? (fun t => t.f_Order = order) with
      | some t => r = ⟨true, t⟩
      | none => r.f_NonNil = false
