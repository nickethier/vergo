import Model

-- If the account holds n, Withdraw takes it and returns true. Otherwise it leaves
-- every account alone and counts what it refused.
def Contract : Prop :=
  ∀ (accounts : List GoRecords.«Account») (log i n balance moves : Int),
    0 ≤ i → accounts[i.toNat]? = some ⟨balance, moves⟩ → balance < 2147483648 → 0 ≤ log → log < 2147483647 →
      implementation ⟨accounts, log⟩ i n =
        if 0 ≤ n ∧ n ≤ balance then .done (true, ⟨accounts.set i.toNat ⟨balance - n, moves⟩, log⟩)
        else .done (false, ⟨accounts, log + 1⟩)
