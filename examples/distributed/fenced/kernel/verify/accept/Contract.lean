import Model

-- The resource may accept the same epoch again, but can never accept
-- an unissued zero token or regress below the highest accepted token.
def Contract : Prop := ∀ token high : Nat,
  implementation token high = true ↔ token ≠ 0 ∧ high ≤ token
