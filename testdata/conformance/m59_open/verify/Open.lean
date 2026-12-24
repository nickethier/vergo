import Model

-- The second result says whether there is an error. The account is a zero struct
-- where Go returns nil.
def Contract : Prop :=
  ∀ (balance : Int),
    implementation balance =
      if 0 ≤ balance ∧ balance ≤ 1000 then (⟨balance, [111, 112, 101, 110]⟩, false)
      else (⟨0, []⟩, true)
