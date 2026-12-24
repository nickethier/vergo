namespace Vergo

/- Go's byte searches are written in assembly for most platforms. These
   definitions state what Vergo trusts them to return. -/

def indexByte (xs : List (BitVec 8)) (c : BitVec 8) : Int :=
  match xs.findIdx? (· == c) with
  | some i => i
  | none => -1

def countByte (xs : List (BitVec 8)) (c : BitVec 8) : Int := xs.count c

/-- The result is -1 without a match. Otherwise it splits the string before the
    first match. -/
theorem indexByte_spec (xs : List (BitVec 8)) (c : BitVec 8) :
    (indexByte xs c = -1 ∧ c ∉ xs) ∨
      ∃ i : Nat, indexByte xs c = i ∧ i < xs.length ∧ c ∈ xs ∧ c ∉ xs.take i ∧
        xs.take i ++ c :: xs.drop (i + 1) = xs := by
  unfold indexByte
  cases found : xs.findIdx? (· == c) with
  | none =>
    refine .inl ⟨rfl, fun member => ?_⟩
    have none := List.findIdx?_eq_none_iff.mp found c member
    simp at none
  | some i =>
    obtain ⟨inside, match_, before⟩ := List.findIdx?_eq_some_iff_getElem.mp found
    have same : xs[i] = c := by simpa using match_
    refine .inr ⟨i, rfl, inside, same ▸ List.getElem_mem inside, fun member => ?_, ?_⟩
    · obtain ⟨j, low, equal⟩ := List.mem_iff_getElem.mp member
      rw [List.length_take] at low
      rw [List.getElem_take] at equal
      exact before j (by omega) (by simpa using equal)
    · rw [← same, List.getElem_cons_drop, List.take_append_drop]

/-- Go first checks whether the string is the byte itself. -/
theorem indexByte_self (xs : List (BitVec 8)) (c : BitVec 8) :
    (if [c] = xs then 0 else indexByte xs c) = indexByte xs c := by
  split
  · rename_i same
    subst same
    simp [indexByte, List.findIdx?_cons]
  · rfl

theorem countByte_spec (xs : List (BitVec 8)) (c : BitVec 8) :
    (countByte xs c = 0 ∧ c ∉ xs) ∨
      ∃ n : Nat, countByte xs c = n ∧ 0 < n ∧ n ≤ xs.length ∧ c ∈ xs := by
  by_cases member : c ∈ xs
  · exact .inr ⟨xs.count c, rfl, List.count_pos_iff.mpr member, List.count_le_length, member⟩
  · exact .inl ⟨by simp [countByte, List.count_eq_zero.mpr member], member⟩

end Vergo
