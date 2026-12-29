import Model

-- A job runs again one step later. Without a positive step there is no plan.
def Contract : Prop :=
  ∀ step last : Int, -indexLimit ≤ last + step → last + step < indexLimit →
    implementation step last = .done (if step ≤ 0 then -1 else last + step)
