import Model

-- Proving exhaustion for every finite budget is stronger than a single timeout.
def Contract : Prop :=
  ∀ fuel : Nat, implementation true fuel = .exhausted ∧
    implementation false (fuel + 1) = .done true
