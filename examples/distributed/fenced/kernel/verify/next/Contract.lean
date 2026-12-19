import Model

-- On the entire uint64 domain the successor saturates, so equality
-- with the input signals exhaustion and no fresh grant is possible.
def Contract : Prop := ∀ epoch : Nat, epoch < 2^64 →
  implementation epoch = min (epoch + 1) (2^64 - 1)
