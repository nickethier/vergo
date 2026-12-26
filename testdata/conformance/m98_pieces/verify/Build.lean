import Model

-- The result is each text followed by a semicolon, whose byte is 59. One visit
-- per text and one to exit are enough, and nothing panics.
def Contract : Prop :=
  ∀ (xs : List (List (BitVec 8))) (fuel : Nat), xs.length < fuel → xs.length < 2147483648 →
    implementation xs fuel = .done (xs.map (· ++ [59])).flatten
