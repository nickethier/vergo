namespace Vergo

/- Go's search for a longer text ends in code that depends on the processor.
   This definition states what Vergo trusts strings.Index to return. -/

def indexText (xs ys : List (BitVec 8)) : Int :=
  match (List.range (xs.length + 1)).find? (fun i => ys.isPrefixOf (xs.drop i)) with
  | some i => i
  | none => -1

/-- A text that is not at any position before i is not inside the first i bytes. -/
theorem prefix_free (xs ys : List (BitVec 8)) (i : Nat) (some : ys ≠ [])
    (clean : ∀ j, j < i → ¬ ys <+: xs.drop j) : ¬ ys <:+: xs.take i := by
  intro ⟨before, after, whole⟩
  have size := congrArg List.length whole
  have positive := List.length_pos_iff.mpr some
  simp only [List.length_append, List.length_take] at size
  apply clean before.length (by omega)
  have split : xs = before ++ (ys ++ (after ++ xs.drop i)) := by
    rw [← List.append_assoc ys, ← List.append_assoc before, ← List.append_assoc before, whole, List.take_append_drop]
  rw [split, List.drop_left]
  exact List.prefix_append _ _

/-- The result is -1 without a match. Otherwise it splits the string around the
    first match. -/
theorem indexText_spec (xs ys : List (BitVec 8)) :
    (indexText xs ys = -1 ∧ ¬ ys <:+: xs) ∨
      ∃ i : Nat, indexText xs ys = i ∧ i + ys.length ≤ xs.length ∧ ys <:+: xs ∧
        (∀ j, j < i → ¬ ys <+: xs.drop j) ∧ (ys ≠ [] → ¬ ys <:+: xs.take i) ∧
        xs.take i ++ ys ++ xs.drop (i + ys.length) = xs := by
  unfold indexText
  cases found : (List.range (xs.length + 1)).find? (fun i => ys.isPrefixOf (xs.drop i)) with
  | none =>
    refine .inl ⟨rfl, fun ⟨before, after, whole⟩ => ?_⟩
    have none := List.find?_eq_none.mp found before.length
      (List.mem_range.mpr (by simp only [← whole, List.length_append]; omega))
    apply none
    rw [List.isPrefixOf_iff_prefix, ← whole, List.append_assoc, List.drop_left]
    exact List.prefix_append ys after
  | some i =>
    obtain ⟨match_, k, inside, same, before⟩ := List.find?_eq_some_iff_getElem.mp found
    simp only [List.length_range] at inside
    simp only [List.getElem_range] at same
    subst same
    obtain ⟨rest, split⟩ := List.isPrefixOf_iff_prefix.mp match_
    have size := congrArg List.length split
    simp only [List.length_append, List.length_drop] at size
    have whole : xs.take k ++ ys ++ xs.drop (k + ys.length) = xs := by
      rw [← List.drop_drop, ← split, List.drop_left, List.append_assoc, split, List.take_append_drop]
    have clean : ∀ j, j < k → ¬ ys <+: xs.drop j := by
      intro j low start
      have no := before j low
      simp only [List.getElem_range, List.isPrefixOf_iff_prefix.mpr start] at no
      contradiction
    exact .inr ⟨k, rfl, by omega, ⟨_, _, whole⟩, clean, fun some => prefix_free xs ys k some clean, whole⟩

end Vergo
