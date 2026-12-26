import Model

-- At the end of the data, Next returns an error and leaves the decoder alone.
-- Before it, Next returns the byte at the position and moves by one.
def Contract : Prop :=
  ∀ (d : GoRecords.«Decoder»),
    ((d.f_In.f_Data.length : Int) ≤ d.f_In.f_At → implementation d = .done (0, true, d)) ∧
    (∀ (b : BitVec 8) (rest : List (BitVec 8)), d.f_In = ⟨b :: rest, 0⟩ → d.f_Count = 0 →
      implementation d = .done (b, false, ⟨⟨b :: rest, 1⟩, 1⟩))
