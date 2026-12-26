import Model

-- An ASCII character is its own byte. A number that is no character becomes
-- the replacement character, which has three bytes.
def Contract : Prop :=
  ∀ r : Int,
    (0 ≤ r → r < 128 → implementation r = [BitVec.ofInt 8 r]) ∧
    (r < 0 ∨ 55296 ≤ r ∧ r < 57344 ∨ 1114111 < r → implementation r = [239, 191, 189])
