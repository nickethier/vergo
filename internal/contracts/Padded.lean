namespace Vergo

/- The text of a number with a width, as in %04d. These definitions state what
   Vergo trusts fmt.Sprintf to write. -/

def zeroPadded (width : Nat) (n : Int) : List (BitVec 8) :=
  if n < 0 then 45 :: (List.replicate (width - (decimal n).length) 48 ++ digits (n.natAbs + 1) n.natAbs [])
  else List.replicate (width - (decimal n).length) 48 ++ decimal n

def spacePadded (width : Nat) (n : Int) : List (BitVec 8) :=
  List.replicate (width - (decimal n).length) 32 ++ decimal n

def spaceFilled (width : Nat) (n : Int) : List (BitVec 8) :=
  decimal n ++ List.replicate (width - (decimal n).length) 32

theorem zeroPadded_length (width : Nat) (n : Int) :
    (zeroPadded width n).length = max width (decimal n).length := by
  unfold zeroPadded
  split
  · next negative =>
    have : (decimal n).length = (digits (n.natAbs + 1) n.natAbs []).length + 1 := by
      rw [decimal, if_pos negative, List.length_cons]
    simp only [List.length_cons, List.length_append, List.length_replicate]; omega
  · simp only [List.length_append, List.length_replicate]; omega

theorem spacePadded_length (width : Nat) (n : Int) :
    (spacePadded width n).length = max width (decimal n).length := by
  simp only [spacePadded, List.length_append, List.length_replicate]; omega

theorem spaceFilled_length (width : Nat) (n : Int) :
    (spaceFilled width n).length = max width (decimal n).length := by
  simp only [spaceFilled, List.length_append, List.length_replicate]; omega

theorem readDigits_zeros (k : Nat) (xs : List (BitVec 8)) :
    readDigits 0 (List.replicate k 48 ++ xs) = readDigits 0 xs := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [readDigits, List.replicate_succ] using ih

/-- The value of a padded text, whose sign is its first character. -/
theorem zeroPadded_spec (width : Nat) (n : Int) : ∃ front, readDigits 0 front = n.natAbs ∧
    (∀ c ∈ front, c ≠ 45) ∧ zeroPadded width n = if n < 0 then 45 :: front else front := by
  obtain ⟨front, same, some, value, each⟩ := digits_spec (n.natAbs + 1) n.natAbs [] (by omega)
  rw [List.append_nil] at same
  refine ⟨List.replicate (width - (decimal n).length) 48 ++ front, by rw [readDigits_zeros, value], ?_, ?_⟩
  · intro c found
    rcases List.mem_append.mp found with zero | digit
    · rw [(List.mem_replicate.mp zero).2]; decide
    · intro sign
      have := each c digit
      rw [sign] at this
      simp at this
  · unfold zeroPadded
    split
    · rw [same]
    · next positive =>
      have text : decimal n = front := by rw [decimal, if_neg positive, same]
      rw [text]

/-- Different numbers have different texts. -/
theorem zeroPadded_inj (width : Nat) (m n : Int) : zeroPadded width m = zeroPadded width n ↔ m = n := by
  refine ⟨fun same => ?_, fun same => same ▸ rfl⟩
  obtain ⟨a, valueA, eachA, textA⟩ := zeroPadded_spec width m
  obtain ⟨b, valueB, eachB, textB⟩ := zeroPadded_spec width n
  rw [textA, textB] at same
  split at same <;> split at same
  · rw [(List.cons.inj same).2] at valueA; omega
  · exact absurd rfl (eachB 45 (by rw [← same]; exact List.mem_cons_self))
  · exact absurd rfl (eachA 45 (by rw [same]; exact List.mem_cons_self))
  · rw [same] at valueA; omega

theorem decimal_no_space (n : Int) : ∀ c ∈ decimal n, c ≠ 32 := by
  obtain ⟨front, _, _, each, same⟩ := decimal_spec n
  intro c found space
  rw [same] at found
  have digit (inside : c ∈ front) : False := by
    have := each c inside
    rw [space] at this
    simp at this
  split at found
  · rcases List.mem_cons.mp found with sign | inside
    · rw [space] at sign; exact absurd sign (by decide)
    · exact digit inside
  · exact digit found

theorem without_spaces (n : Int) : (decimal n).filter (· != 32) = decimal n :=
  List.filter_eq_self.mpr fun c found => by simpa using decimal_no_space n c found

theorem spacePadded_inj (width : Nat) (m n : Int) : spacePadded width m = spacePadded width n ↔ m = n := by
  refine ⟨fun same => ?_, fun same => same ▸ rfl⟩
  have := congrArg (List.filter (· != 32)) same
  simp only [spacePadded, List.filter_append, without_spaces, List.filter_replicate] at this
  exact (decimal_inj m n).mp (by simpa using this)

theorem spaceFilled_inj (width : Nat) (m n : Int) : spaceFilled width m = spaceFilled width n ↔ m = n := by
  refine ⟨fun same => ?_, fun same => same ▸ rfl⟩
  have := congrArg (List.filter (· != 32)) same
  simp only [spaceFilled, List.filter_append, without_spaces, List.filter_replicate] at this
  exact (decimal_inj m n).mp (by simpa using this)

end Vergo
