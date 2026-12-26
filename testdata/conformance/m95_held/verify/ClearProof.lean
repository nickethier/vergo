import Contract

private theorem wrap {x : Int} (low : 0 ≤ x) (high : x < 2147483648) :
    (BitVec.ofInt 64 x).toInt = x ∧ (BitVec.ofInt 32 x).toInt = x := by
  simp only [BitVec.toInt_ofInt]
  constructor <;> exact Int.bmod_eq_of_le (by omega) (by omega)

private abbrev cleared (item : GoRecords.«Item») : GoRecords.«Item» := ⟨item.f_Name, 0⟩

private theorem visits (c : GoRecords.«Cart») (changes : Int) (after before : List GoRecords.«Item»)
    (bound : before.length + after.length < 2147483648) (fuel : Nat) (enough : after.length < fuel) :
    run c fuel ((before.length : Int) - 1) ((before.length + after.length : Nat) : Int) ⟨before ++ after, changes⟩ =
      .done ⟨before ++ after.map cleared, changes⟩ := by
  induction after generalizing before fuel with
  | nil =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [List.length_nil, Nat.add_zero] at bound
    rw [run, step]
    simp only [show (1 : Int) + (before.length - 1) = before.length by omega, wrap (x := before.length) (by omega) (by omega),
      List.length_nil, Nat.add_zero, Int.lt_irrefl, if_false, List.append_nil, List.map_nil]
  | cons item after ih =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [List.length_cons] at bound enough
    have next := ih (before ++ [cleared item]) (by simp; omega) f (by omega)
    have here : (before.length : Int) < ((before.length + (after.length + 1) : Nat) : Int) := by omega
    rw [run, step]
    simp only [show (1 : Int) + (before.length - 1) = before.length by omega,
      wrap (x := before.length) (by omega) (by omega), List.length_append, List.length_cons, here, if_true,
      Int.natCast_nonneg, true_and, Int.toNat_natCast]
    simpa [Nat.add_assoc, Nat.add_comm 1 after.length] using next

theorem proved : Contract := by
  intro items changes fuel enough bound
  simpa [implementation, entry] using visits ⟨items, changes⟩ changes items [] (by simpa using bound) fuel enough
