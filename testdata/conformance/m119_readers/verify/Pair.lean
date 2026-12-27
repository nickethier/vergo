import Model

-- The decoder reads two bytes in order. It keeps the error of a short message.
def Contract : Prop :=
  (∀ (a b : BitVec 8), ∃ err,
    implementation [a, b] = .done (a.setWidth 16 <<< 8 ||| b.setWidth 16, err) ∧ err.f_Kind = 0) ∧
  (∀ (a : BitVec 8), ∃ err, implementation [a] = .done (a.setWidth 16 <<< 8, err) ∧ err.f_Kind ≠ 0) ∧
  (∃ err, implementation [] = .done (0, err) ∧ err.f_Kind ≠ 0)
