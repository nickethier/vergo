import Model

-- Every known plan has 1 to 25 seats. An unknown name gives the zero plan.
def Contract : Prop :=
  ∀ name : List (BitVec 8),
    if (implementation name).2 = true then
      1 ≤ (implementation name).1.f_Seats ∧ (implementation name).1.f_Seats ≤ 25
    else (implementation name).1 = ⟨[], 0, false⟩
