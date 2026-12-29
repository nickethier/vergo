import Model

-- The frame starts with the kind and the length, for every body.
def Contract : Prop :=
  ∀ (kind : BitVec 8) (body : List (BitVec 8)),
    implementation kind body = .done (kind :: BitVec.ofNat 8 body.length :: body)
