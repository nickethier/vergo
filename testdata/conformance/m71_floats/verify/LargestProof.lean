import Contract

private theorem next {w : Nat} (n : Nat) (h : n < 2 ^ 31) (hw : w = 32 ∨ w = 64) :
    (BitVec.ofInt w (1 + ((n : Int) - 1))).toInt = n := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  rcases hw with rfl | rfl <;> omega

private theorem keeps {b x y : BitVec 64} (h : ¬ Vergo.Float64.lt b y) (up : Vergo.Float64.lt b x) :
    ¬ Vergo.Float64.lt x y := by
  intro over
  simp only [Vergo.Float64.lt, Vergo.Float.lt] at *
  exact h ⟨up.1, over.2.1, by omega⟩

-- best is right for the first n elements.
private theorem visits (xs : List (BitVec 64)) (small : xs.length < 2 ^ 31) (fuel n : Nat) (best : BitVec 64)
    (hn : n ≤ xs.length) (enough : xs.length - n < fuel)
    (above : ∀ (i : Nat) (h : i < xs.length), i < n → ¬ Vergo.Float64.lt best xs[i])
    (from_ : best ∈ xs ∨ best = 0xffefffffffffffff) :
    ∃ r, run xs fuel best ((n : Int) - 1) xs.length = .done r ∧ (∀ x ∈ xs, ¬ Vergo.Float64.lt r x) ∧
      (r ∈ xs ∨ r = 0xffefffffffffffff) := by
  induction fuel generalizing n best with
  | zero => omega
  | succ f ih =>
    rw [run, step, next n (by omega)]
    rotate_left
    · simp
    by_cases more : n < xs.length
    · have get : (xs[(n : Int).toNat]?).getD 0 = xs[n] := by simp [more]
      rw [if_pos (by omega), if_pos (by omega), get]
      have back : (n : Int) = ((n + 1 : Nat) : Int) - 1 := by omega
      split
      · rename_i eq
        split at eq <;> cases eq
        · rename_i up
          rw [back]
          refine ih (n + 1) _ (by omega) (by omega) (fun i h hi => ?_) (.inl (List.getElem_mem more))
          by_cases last : i = n
          · subst last
            simp only [Vergo.Float64.lt, Vergo.Float.lt]
            omega
          · exact keeps (above i h (by omega)) up
        · rename_i same
          rw [back]
          refine ih (n + 1) _ (by omega) (by omega) (fun i h hi => ?_) from_
          by_cases last : i = n
          · subst last; exact same
          · exact above i h (by omega)
      · rename_i no
        split at no <;> exact absurd rfl (no _ _ _)
    · rw [if_neg (by omega)]
      refine ⟨best, rfl, fun x hx => ?_, from_⟩
      obtain ⟨i, h, rfl⟩ := List.getElem_of_mem hx
      exact above i h (by omega)

theorem proved : Contract := by
  intro xs fuel small enough
  exact visits xs small fuel 0 _ (by omega) (by omega) (fun i h hi => by omega) (.inr rfl)
