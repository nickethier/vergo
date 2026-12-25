import Contract

private theorem digit : ∀ c : BitVec 8,
    Callee0.Callee0.Callee0.implementation c = decide (48 ≤ c.toNat ∧ c.toNat ≤ 57) := by decide

private theorem runs (size s : List (BitVec 8)) (fuel : Nat) (enough : s.length < fuel) :
    Callee0.Callee0.run size fuel s = .done (s.dropWhile fun c => 48 ≤ c.toNat ∧ c.toNat ≤ 57) := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    cases s with
    | nil => rfl
    | cons c rest =>
      rw [Callee0.Callee0.run]
      by_cases h : 48 ≤ c.toNat ∧ c.toNat ≤ 57
      · have next : Callee0.Callee0.step size (c :: rest) = .next rest := by
          simp [Callee0.Callee0.step, digit, h]
          omega
        rw [next]
        simpa [h] using ih rest (by simpa using enough)
      · have done : Callee0.Callee0.step size (c :: rest) = .done (c :: rest) := by
          simp [Callee0.Callee0.step, digit, h]
        rw [done]
        simp [h]

theorem proved : Contract := by
  intro size fuel enough
  cases size with
  | nil => rfl
  | cons c rest =>
    simp [implementation, Callee0.implementation, Callee0.Callee0.implementation, Callee0.Callee0.entry,
      runs _ _ _ enough, ran0, Callee0.ran0, Vergo.Run.bind]
