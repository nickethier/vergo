import Model

-- The division runs before fmt.Errorf does, so its panic stays in the model.
def Contract : Prop :=
  ∀ total n : Int,
    implementation total n =
      if 0 ≤ total then .done false else if n = 0 then .panic else .done true
