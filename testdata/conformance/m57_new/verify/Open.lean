import Model

-- The result has every change that Open made to the account that New returned.
def Contract : Prop :=
  ∀ (balance slot : Int),
    -9223372036854775808 ≤ balance → balance < 9223372036854775808 →
    implementation balance slot =
      let left := if 1 ≤ balance then balance - 1 else 0
      let owner := if balance < 0 then [] else [110, 101, 119]
      if slot = 0 then .done ⟨left, #v[1, 2], owner⟩
      else if slot = 1 then .done ⟨left, #v[0, 3], owner⟩
      else .panic
