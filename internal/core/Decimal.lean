namespace Vergo

/- The decimal digits of a number. This definition states what Vergo trusts
   fmt.Sprintf to write for a whole number. -/

def digits : Nat → Nat → List (BitVec 8) → List (BitVec 8)
  | 0, _, rest => rest
  | fuel + 1, n, rest =>
    if n < 10 then BitVec.ofNat 8 (48 + n) :: rest
    else digits fuel (n / 10) (BitVec.ofNat 8 (48 + n % 10) :: rest)

def decimal (n : Int) : List (BitVec 8) :=
  if n < 0 then 45 :: digits (n.natAbs + 1) n.natAbs [] else digits (n.natAbs + 1) n.natAbs []

/-- Reads digits back, behind the number that came before them. -/
def readDigits (before : Nat) (xs : List (BitVec 8)) : Nat :=
  xs.foldl (fun n c => n * 10 + (c.toNat - 48)) before

theorem digits_spec (fuel n : Nat) (rest : List (BitVec 8)) (enough : n < fuel) :
    ∃ front, digits fuel n rest = front ++ rest ∧ front ≠ [] ∧ readDigits 0 front = n ∧
      ∀ c ∈ front, 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  induction fuel generalizing n rest with
  | zero => omega
  | succ fuel ih =>
    have digit (d : Nat) (small : d < 10) : (BitVec.ofNat 8 (48 + d)).toNat = 48 + d := by
      rw [BitVec.toNat_ofNat]; omega
    rw [digits]
    split
    · next small =>
      refine ⟨[BitVec.ofNat 8 (48 + n)], rfl, by simp, ?_, ?_⟩
      · simp only [readDigits, List.foldl_cons, List.foldl_nil, digit n small]; omega
      · intro c found
        rw [List.mem_singleton.mp found, digit n small]; omega
    · next large =>
      obtain ⟨front, same, _, value, each⟩ := ih (n / 10) (BitVec.ofNat 8 (48 + n % 10) :: rest) (by omega)
      have last := digit (n % 10) (by omega)
      refine ⟨front ++ [BitVec.ofNat 8 (48 + n % 10)], by simp [same], by simp, ?_, ?_⟩
      · rw [readDigits] at value ⊢
        rw [List.foldl_append, value, List.foldl_cons, List.foldl_nil, last]; omega
      · intro c found
        rcases List.mem_append.mp found with inside | end_
        · exact each c inside
        · rw [List.mem_singleton.mp end_, last]; omega

/-- The digits of n follow a minus sign if n is negative. -/
theorem decimal_spec (n : Int) : ∃ front, front ≠ [] ∧ readDigits 0 front = n.natAbs ∧
    (∀ c ∈ front, 48 ≤ c.toNat ∧ c.toNat ≤ 57) ∧ decimal n = if n < 0 then 45 :: front else front := by
  obtain ⟨front, same, some, value, each⟩ := digits_spec (n.natAbs + 1) n.natAbs [] (by omega)
  exact ⟨front, some, value, each, by rw [decimal, same, List.append_nil]⟩

theorem decimal_length (n : Int) : 1 ≤ (decimal n).length := by
  obtain ⟨front, some, _, _, same⟩ := decimal_spec n
  have := List.length_pos_iff.mpr some
  rw [same]; split <;> (try rw [List.length_cons]) <;> omega

/-- Different numbers have different texts. -/
theorem decimal_inj (m n : Int) : decimal m = decimal n ↔ m = n := by
  refine ⟨fun same => ?_, fun same => same ▸ rfl⟩
  obtain ⟨a, someA, valueA, eachA, textA⟩ := decimal_spec m
  obtain ⟨b, someB, valueB, eachB, textB⟩ := decimal_spec n
  have sign (xs : List (BitVec 8)) (each : ∀ c ∈ xs, 48 ≤ c.toNat ∧ c.toNat ≤ 57) (ys : List (BitVec 8)) :
      45 :: ys ≠ xs := by
    intro same
    have := each 45 (by rw [← same]; exact List.mem_cons_self)
    simp at this
  rw [textA, textB] at same
  split at same <;> split at same
  · rw [(List.cons.inj same).2] at valueA; omega
  · exact absurd same (sign b eachB a)
  · exact absurd same.symm (sign a eachA b)
  · rw [same] at valueA; omega

end Vergo
