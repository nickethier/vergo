import Contract

-- A count wraps at the size of its type, but stays below the length.
theorem next (i modulus : Nat) (small : 2 * (i + 1) < modulus) :
    (1 + (i : Int)).bmod modulus = ((i + 1 : Nat) : Int) := by
  rw [Int.bmod, Int.emod_eq_of_lt (by omega) (by omega), if_pos (by omega)]
  omega

theorem visits (s : List (BitVec 8)) (size : (s.length : Int) < indexLimit) (clean : ∀ c ∈ s, c ≠ 33) :
    ∀ (left fuel i : Nat) (good : Int), i + left = s.length → left < fuel →
      run s fuel (i : Int) ⟨good, 0, false⟩ = .done false := by
  simp only [indexLimit] at size
  intro left
  induction left with
  | zero =>
    intro fuel i good position enough
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    obtain rfl : i = s.length := by omega
    simp [run, step, Callee1.implementation]
  | succ left ih =>
    intro fuel i good position enough
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have below : i < s.length := by omega
    have other : s[i] ≠ 33 := clean _ (List.getElem_mem below)
    have := fun good => ih f (i + 1) good (by omega) (by omega)
    simp only [run, step, Callee0.implementation, Int.toNat_natCast, List.getElem?_eq_getElem below, Option.getD_some]
    rw [if_pos (by omega), if_pos (by omega), if_neg other]
    simp only [BitVec.toInt_ofInt]
    rw [next i _ ?small]
    case small => omega
    exact this _

theorem proved : Contract := by
  intro s fuel size enough clean
  exact visits s size clean s.length fuel 0 0 (by omega) enough
