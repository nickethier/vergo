import Model

-- Without a total the result is 0. For every total up to 40 it is the nearest
-- whole number to the exact percentage, and a half goes up.
def Contract : Prop :=
  (∀ done total : Int, total ≤ 0 → implementation done total = .done 0) ∧
  ∀ total < 41, 0 < total → ∀ done < total + 1,
    implementation (done : Nat) (total : Nat) = .done (((200 * done + total) / (2 * total) : Nat) : Int)
