import Contract

-- The index wraps at the size of int, but stays below the length.
theorem next (done modulus : Nat) (small : 2 * done < modulus) :
    (1 + ((done : Int) - 1)).bmod modulus = done := by
  rw [show 1 + ((done : Int) - 1) = done by omega]
  rw [Int.bmod, Int.emod_eq_of_lt (by omega) (by omega), if_pos (by omega)]

theorem loop (s : GoRecords.Set) (size : s.f_words.length < indexLimit) :
    ∀ (left fuel done : Nat) (total : BitVec 64), done + left = s.f_words.length → left < fuel →
      run s fuel total ((done : Int) - 1) s.f_words.length = .done ((s.f_words.drop done).foldl (· + ·) total) := by
  simp only [indexLimit] at size
  intro left
  induction left with
  | zero =>
    intro fuel done total position enough
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [run, step, BitVec.toInt_ofInt]
    rw [next done _ ?small]
    case small => omega
    rw [if_neg (by omega), List.drop_of_length_le (by omega)]
    rfl
  | succ left ih =>
    intro fuel done total position enough
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have below : done < s.f_words.length := by omega
    simp only [run, step, BitVec.toInt_ofInt]
    rw [next done _ ?small]
    case small => omega
    rw [if_pos (by omega), if_pos (by omega), List.drop_eq_getElem_cons below]
    have := ih f (done + 1) (total + s.f_words[done]) (by omega) (by omega)
    simp only [Int.toNat_natCast, List.getElem?_eq_getElem below, Option.getD_some, List.foldl_cons]
    rw [← this]
    congr 1
    omega

theorem proved : Contract := by
  intro s fuel size enough
  exact loop s size s.f_words.length fuel 0 0 (by omega) (by omega)
