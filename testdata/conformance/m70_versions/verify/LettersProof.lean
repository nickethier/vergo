import Contract

private theorem next (w i : Nat) (wide : 32 ≤ w) (small : i < 2147483648 - 1) :
    (BitVec.ofInt w (1 + (i : Int))).toInt = ((i + 1 : Nat) : Int) := by
  have large : 2 ^ 32 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) wide
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  omega

/-- trim removes only spaces, and what is left starts with something else. -/
private theorem trim (s : List (BitVec 8)) (fuel : Nat) (h : s.length < fuel) :
    ∃ spaces rest, ran0 (Callee0.implementation s fuel) = .done rest ∧ s = spaces ++ rest ∧
      (∀ c ∈ spaces, c = 32) ∧ (∀ c more, rest = c :: more → c ≠ 32) := by
  suffices visits : ∀ (input t : List (BitVec 8)) (f : Nat), t.length < f →
      ∃ spaces rest, Callee0.run input f t = .done rest ∧ t = spaces ++ rest ∧
        (∀ c ∈ spaces, c = 32) ∧ (∀ c more, rest = c :: more → c ≠ 32) by
    obtain ⟨spaces, rest, result, facts⟩ := visits s s fuel h
    exact ⟨spaces, rest, congrArg ran0 result, facts⟩
  intro input t f
  induction f generalizing t with
  | zero => omega
  | succ f ih =>
    intro h
    rcases t with _ | ⟨c, t⟩
    · exact ⟨[], [], by simp [Callee0.run, Callee0.step], by simp⟩
    by_cases space : c = 32
    · obtain ⟨spaces, rest, result, split, all, first⟩ := ih t (by simpa using h)
      refine ⟨c :: spaces, rest, ?_, by simp [split], by simpa [space] using all, first⟩
      have stepped : Callee0.step input (c :: t) = .next t := by simp [Callee0.step, space]; omega
      rw [Callee0.run, stepped]
      exact result
    · refine ⟨[], c :: t, ?_, rfl, by simp, ?_⟩
      · have stopped : Callee0.step input (c :: t) = .done (c :: t) := by
          simp [Callee0.step]
          exact fun same => absurd same space
        rw [Callee0.run, stopped]
      · intro d more same
        simp at same
        exact same.1 ▸ space

private theorem visits (input : List (BitVec 8)) (budget fuel : Nat) (t : List (BitVec 8)) (n : Nat)
    (small : n + t.length < 2147483648) (enough : t.length < budget) (h : t.length < fuel) :
    ∃ m : Nat, run input budget fuel t n = .done m ∧ n ≤ m ∧ m ≤ n + t.length ∧ (m = n ↔ t = []) := by
  induction fuel generalizing t n with
  | zero => omega
  | succ f ih =>
    rcases t with _ | ⟨c, t⟩
    · exact ⟨n, by simp [run, step], by simp⟩
    simp only [List.length_cons] at small enough h
    obtain ⟨spaces, rest, call, split, _⟩ := trim t budget (by omega)
    have shorter : rest.length ≤ t.length := by
      rw [split, List.length_append]
      omega
    obtain ⟨m, result, low, high, _⟩ := ih rest (n + 1) (by omega) (by omega) (by omega)
    refine ⟨m, ?_, by omega, by simp; omega, by simp; omega⟩
    have stepped : step input budget (c :: t) n = .next rest ((n + 1 : Nat) : Int) := by
      rw [step, next _ n (by decide) (by omega)]
      simp [call, Vergo.Run.bind]
      omega
    rw [run, stepped]
    exact result

theorem proved : Contract := by
  intro s fuel small h
  obtain ⟨spaces, rest, call, split, all, first⟩ := trim s fuel h
  have shorter : rest.length ≤ s.length := by
    rw [split, List.length_append]
    omega
  obtain ⟨m, result, _, high, zero⟩ := visits s fuel fuel rest 0 (by omega) (by omega) (by omega)
  refine ⟨m, ?_, by omega, by omega, ?_⟩
  · rw [implementation, entry, call]
    exact result
  · rw [Int.natCast_eq_zero, zero]
    constructor
    · intro empty c member
      rw [split, empty, List.append_nil] at member
      exact all c member
    · intro spaces
      rcases rest with _ | ⟨c, more⟩
      · rfl
      · exact absurd (spaces c (by simp [split])) (first c more rfl)
