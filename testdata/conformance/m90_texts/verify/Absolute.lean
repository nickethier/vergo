import Model

-- The bytes 58 47 47 are "://".
def Contract : Prop :=
  ∀ s : List (BitVec 8), implementation s = true ↔ [58, 47, 47] <:+: s
