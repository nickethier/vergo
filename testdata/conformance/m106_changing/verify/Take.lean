import Model

-- Take never leaves less than zero, and a refused call changes nothing.
def Contract : Prop :=
  ∀ (c : GoRecords.«Counter») (k : Int), 0 ≤ c.f_n → c.f_n < 2147483648 →
    (0 ≤ k ∧ k ≤ c.f_n → implementation c k = (true, ⟨c.f_mu, c.f_n - k⟩)) ∧
    (k < 0 ∨ c.f_n < k → implementation c k = (false, c))
