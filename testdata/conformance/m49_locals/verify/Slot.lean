import Model

-- Both names reach the same struct, so all three writes count.
def Contract : Prop :=
  ∀ (a : GoRecords.Account) (slot : Int),
    implementation a slot =
      if slot = 0 then .done (a.f_used[0] + 2)
      else if slot = 1 then .done (a.f_used[1] + 4)
      else .panic
