import Model

-- The function gets the address of account i. It takes one from its balance and
-- leaves the other accounts alone.
def Contract : Prop :=
  ∀ (accounts : List GoRecords.«Account») (log i balance moves : Int),
    0 ≤ i → accounts[i.toNat]? = some ⟨balance, moves⟩ → -2147483648 < balance → balance < 2147483648 →
      ∃ after, implementation ⟨accounts, log⟩ i = .done ⟨after, log⟩ ∧
        after[i.toNat]? = some ⟨balance - 1, moves⟩ ∧ ∀ j, j ≠ i.toNat → after[j]? = accounts[j]?
