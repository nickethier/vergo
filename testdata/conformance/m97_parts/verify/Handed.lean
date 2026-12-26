import Model

-- Both functions move the same cursor: by two, then by one, and then one byte is
-- read. There is no byte left to read in a shorter message.
def Contract : Prop :=
  (∀ (a b c d : BitVec 8), implementation [a, b, c, d] = .done (d + 100, 4)) ∧
  (∀ (a b c : BitVec 8), implementation [a, b, c] = .panic)
