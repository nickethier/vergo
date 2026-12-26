import Model

-- Only account i changes: it gets n more and counts one move. An index without an
-- account panics.
def Contract : Prop :=
  (∀ (accounts : List GoRecords.«Account») (log i n balance moves : Int),
    0 ≤ i → accounts[i.toNat]? = some ⟨balance, moves⟩ →
    -2147483648 ≤ balance + n → balance + n < 2147483648 → 0 ≤ moves → moves < 2147483647 →
      implementation ⟨accounts, log⟩ i n = .done ⟨accounts.set i.toNat ⟨balance + n, moves + 1⟩, log⟩) ∧
  (∀ (b : GoRecords.«Bank») (i n : Int), i < 0 ∨ b.f_Accounts.length ≤ i → implementation b i n = .panic)
