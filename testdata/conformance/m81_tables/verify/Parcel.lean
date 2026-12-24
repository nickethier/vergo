import Model

-- The bands of the table, without the free one. The search ends after at most
-- four visits to the loop header.
def Contract : Prop :=
  ∀ (weight : Int) (fuel : Nat), 4 ≤ fuel →
    implementation weight fuel =
      if 2 ≤ weight ∧ weight ≤ 5 then .done 4 true
      else if 6 ≤ weight ∧ weight ≤ 10 then .done 7 true
      else if 20 ≤ weight ∧ weight ≤ 30 then .done 15 true
      else .done 0 false
