import Model

-- Area runs the method of the type in s: 0 for a dot, side times side for a
-- square. It panics for a nil interface and for a square behind a nil pointer.
def Contract : Prop :=
  ∀ (s : GoRecords.«shape»),
    (s.f_Kind = 0 → implementation s = .panic) ∧
    (s.f_Kind = 1 → implementation s = .done 0) ∧
    (s.f_Kind = 3 → implementation s = .done (BitVec.ofInt 64 (s.f_Square.f_Side * s.f_Square.f_Side)).toInt) ∧
    (s.f_Kind = 4 → s.f_SquarePointer.f_NonNil = false → implementation s = .panic)
