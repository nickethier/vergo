import Contract

-- Add keeps the amount in use between zero and the size.
theorem keeps (c : GoRecords.«Cache») (n : Int) (low : 0 ≤ c.f_used) (high : c.f_used ≤ c.f_max) (bound : c.f_max < 2 ^ 63) :
    0 ≤ (Callee1.implementation c n).2.f_used ∧
    (Callee1.implementation c n).2.f_used ≤ (Callee1.implementation c n).2.f_max ∧
    (Callee1.implementation c n).2.f_max = c.f_max := by
  have word (x : Int) (_ : 0 ≤ x) (_ : x < 2 ^ 63) : (BitVec.ofInt 64 x).toInt = x := by
    simp only [BitVec.toInt_ofInt, Int.bmod]
    omega
  simp only [Callee1.implementation]
  grind

theorem proved : Contract := by
  intro max a b bound
  by_cases small : max ≤ 0
  · simp [implementation, Callee0.implementation, small]
  · simp only [implementation, Callee0.implementation, small, if_false, decide_false]
    grind [keeps]
