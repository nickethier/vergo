import Model

-- Filled sets three fields and leaves the wait out.
def Contract : Prop :=
  ∀ (n : Int) (name : List (BitVec 8)),
    (implementation n name).f_Retries = ⟨true, n⟩ ∧
    (implementation n name).f_Name = ⟨true, name⟩ ∧
    (implementation n name).f_Strict = ⟨true, decide (0 < n)⟩ ∧
    (implementation n name).f_Wait.f_NonNil = false
