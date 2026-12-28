import Model

-- Four bytes give the number and leave the rest. A shorter message gives an error.
def Contract : Prop :=
  (∀ (a b c d : BitVec 8) (rest : List (BitVec 8)), rest.length < 2 ^ 31 - 4 →
    implementation (a :: b :: c :: d :: rest) = .done
      (a.setWidth 32 <<< 24 ||| b.setWidth 32 <<< 16 ||| c.setWidth 32 <<< 8 ||| d.setWidth 32, rest.length, false)) ∧
  (∀ (a b c : BitVec 8), implementation [a, b, c] = .done (0, 0, true)) ∧
  implementation [] = .done (0, 0, true)
