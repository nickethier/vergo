import Model

-- Admit returns an error exactly when the room is closed or full. An early
-- visitor counts, and a late one does not and is still no error.
def Contract : Prop :=
  ∀ (count hour : Int), -2147483648 ≤ count → count < 2147483647 →
    implementation count hour =
      (if 22 ≤ hour then 0 else if 40 ≤ count then 40 else if 20 ≤ hour then count else count + 1,
        decide (22 ≤ hour ∨ 40 ≤ count))
