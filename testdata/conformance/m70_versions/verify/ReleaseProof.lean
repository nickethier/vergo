import Contract

private theorem next (w i : Nat) (wide : 32 ≤ w) (small : i < 2147483648 - 1) :
    (BitVec.ofInt w (1 + (i : Int))).toInt = ((i + 1 : Nat) : Int) := by
  have large : 2 ^ 32 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) wide
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  omega

private theorem visits (s : List (BitVec 8)) (fuel i : Nat) (small : s.length < 2147483648)
    (inside : i ≤ s.length) (h : s.length - i < fuel) (before : ∀ c ∈ s.take i, 48 ≤ c ∧ c ≤ 57) :
    ∃ a b, Callee0.run s fuel i = .done a b ∧ s = a ++ b ∧ ∀ c ∈ a, 48 ≤ c ∧ c ≤ 57 := by
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
    by_cases digit : ∃ c, s[i]? = some c ∧ 48 ≤ c ∧ c ≤ 57
    · obtain ⟨c, at_, low, high⟩ := digit
      obtain ⟨more, same⟩ := List.getElem?_eq_some_iff.mp at_
      have stepped : Callee0.step s i = .next ((i + 1 : Nat) : Int) := by
        rw [Callee0.step, next _ i (by decide) (by omega)]
        simp [same, more]
        exact (if_pos low).trans (if_pos high)
      rw [Callee0.run, stepped]
      refine ih (i + 1) (by omega) (by omega) ?_
      intro d member
      rw [List.take_succ, at_] at member
      rcases List.mem_append.mp member with old | new
      · exact before d old
      · simp at new
        exact new ▸ ⟨low, high⟩
    · refine ⟨s.take i, s.drop i, ?_, (List.take_append_drop i s).symm, before⟩
      have stopped : Callee0.step s i = .done (s.take i) (s.drop i) := by
        rw [Callee0.step]
        by_cases more : i < s.length
        · have at_ : s[i]? = some s[i] := List.getElem?_eq_getElem more
          by_cases low : 48 ≤ s[i]
          · have high : ¬ s[i] ≤ 57 := fun high => digit ⟨_, at_, low, high⟩
            simp [more, inside]
            exact fun _ => BitVec.not_le.mp high
          · simp [more, inside]
            exact fun yes => absurd yes low
        · simp [more, inside]
      rw [Callee0.run, stopped]

private theorem digits (s : List (BitVec 8)) (fuel : Nat) (small : s.length < 2147483648)
    (h : s.length < fuel) :
    ∃ a b, ran0 (Callee0.implementation s fuel) = .done (a, b) ∧ s = a ++ b ∧ ∀ c ∈ a, 48 ≤ c ∧ c ≤ 57 := by
  obtain ⟨a, b, result, split, all⟩ := visits s fuel 0 small (by omega) (by omega) (by simp)
  exact ⟨a, b, congrArg ran0 result, split, all⟩

theorem proved : Contract := by
  intro v fuel small h
  obtain ⟨major, rest, first, split, all⟩ := digits v fuel small h
  rw [implementation, first]
  simp only [Vergo.Run.bind]
  rcases rest with _ | ⟨dot, rest⟩
  · exact ⟨[], [], false, by simp, by simp⟩
  have shorter : rest.length < v.length := by
    rw [split, List.length_append, List.length_cons]
    omega
  obtain ⟨minor, last, second, parts, both⟩ := digits rest fuel (by omega) (by omega)
  by_cases none : major = []
  · exact ⟨[], [], false, by simp [none], by simp⟩
  by_cases point : dot = 46
  · refine ⟨major, minor, decide (minor ≠ [] ∧ last = []), ?_, ?_⟩
    · simp only [none, point, if_false]
      simp [second]
      by_cases empty : minor = [] <;> simp [empty] <;> omega
    · intro ok
      obtain ⟨some, ended⟩ := of_decide_eq_true ok
      refine ⟨?_, ⟨none, all⟩, some, both⟩
      rw [split, parts, ended, point, List.append_nil]
  · exact ⟨[], [], false, by simp [none]; exact fun same => absurd same point, by simp⟩
