import Model

-- Mean panics if there is nothing to divide by. Otherwise it returns the quotient and
-- keeps the new sum.
def Contract : Prop :=
  (∀ (sum : Int), implementation ⟨sum, 0⟩ = .panic) ∧
  (∀ (count : Int), count ≠ 0 → ∃ (mean : Int) (m : GoRecords.«Meter»),
    implementation ⟨7, count⟩ = .done (mean, m) ∧ m = ⟨8, count⟩) ∧
  implementation ⟨7, 2⟩ = .done (4, ⟨8, 2⟩)
