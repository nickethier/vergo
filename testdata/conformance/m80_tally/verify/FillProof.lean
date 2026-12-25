import Contract

-- A count wraps at the size of its type, but stays below the length.
theorem next (i modulus : Nat) (small : 2 * (i + 1) < modulus) :
    (1 + (i : Int)).bmod modulus = ((i + 1 : Nat) : Int) := by
  rw [Int.bmod, Int.emod_eq_of_lt (by omega) (by omega), if_pos (by omega)]
  omega

theorem visits (s : List (BitVec 8)) (size : (s.length : Int) < indexLimit) (clean : ∀ c ∈ s, c ≠ 33) :
    ∀ (left fuel i : Nat), i + left = s.length → left < fuel →
      run s fuel (i : Int) ⟨i, 0, false⟩ = .done ⟨s.length, 0, false⟩ := by
  simp only [indexLimit] at size
  intro left
  induction left with
  | zero =>
    intro fuel i position enough
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    obtain rfl : i = s.length := by omega
    simp [run, step]
  | succ left ih =>
    intro fuel i position enough
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have below : i < s.length := by omega
    have good : s[i] ≠ 33 := clean _ (List.getElem_mem below)
    have := ih f (i + 1) (by omega) (by omega)
    simp only [run, step, Callee0.implementation, Int.toNat_natCast, List.getElem?_eq_getElem below, Option.getD_some]
    rw [if_pos (by omega), if_pos (by omega), if_neg good]
    simp only [BitVec.toInt_ofInt]
    -- On a 32-bit target the index and the count have different sizes.
    repeat rw [next i _ (by omega)]
    exact this

theorem proved : Contract := by
  intro s fuel size enough clean
  exact visits s size clean s.length fuel 0 (by omega) enough
