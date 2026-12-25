import Model

-- The 25 characters that Unicode calls white space. The search in the table
-- visits the loop header at most six times.
def Contract : Prop :=
  ∀ (r : Int) (fuel : Nat), 0 ≤ r → r < 2147483648 → 6 ≤ fuel →
    implementation r fuel = .done (decide
      (9 ≤ r ∧ r ≤ 13 ∨ r = 32 ∨ r = 133 ∨ r = 160 ∨ r = 5760 ∨ 8192 ≤ r ∧ r ≤ 8202 ∨
        r = 8232 ∨ r = 8233 ∨ r = 8239 ∨ r = 8287 ∨ r = 12288))
