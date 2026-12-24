import Model

-- An index outside the slice panics. Every name in it has at most three bytes.
def Contract : Prop :=
  ∀ i : Int,
    if 0 ≤ i ∧ i < 5 then ∃ day, implementation i = .done day ∧ day.length ≤ 3
    else implementation i = .panic
