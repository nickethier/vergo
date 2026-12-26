import Contract

private theorem wrap {x : Int} (low : 0 ≤ x) (high : x < 2147483648) :
    (BitVec.ofInt 64 x).toInt = x ∧ (BitVec.ofInt 32 x).toInt = x := by
  simp only [BitVec.toInt_ofInt]
  constructor <;> exact Int.bmod_eq_of_le (by omega) (by omega)

-- The map counts the strings that the loop has passed.
private def Counts (before : List (List (BitVec 8))) (m : List (List (BitVec 8) × Int)) : Prop :=
  ∀ x, m.lookup x = if x ∈ before then some (before.count x : Int) else none

private theorem counted {before m} (h : Counts before m) (y : List (BitVec 8)) :
    Counts (before ++ [y]) ((y, 1 + (m.lookup y).getD 0) :: m) := by
  intro x
  by_cases e : x = y
  · subst e
    by_cases i : x ∈ before <;> simp [List.lookup, h x, i, List.count_append, Int.add_comm, List.count_eq_zero_of_not_mem]
  · have n : (x == y) = false := by simp [e]
    have n' : (y == x) = false := by simp [Ne.symm e]
    simp [List.lookup, n, n', h x, e, List.count_append, List.count_cons]

private theorem visits (xs after before : List (List (BitVec 8))) (m : List (List (BitVec 8) × Int)) (all : xs = before ++ after)
    (counts : Counts before m) (bound : xs.length < 2147483648) (fuel : Nat) (enough : after.length < fuel) :
    ∃ r, run xs fuel ((before.length : Int) - 1) m (xs.length : Int) = .done r ∧ Counts xs r := by
  induction after generalizing before m fuel with
  | nil =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [List.append_nil] at all
    subst all
    refine ⟨m, ?_, counts⟩
    rw [run, step]
    simp only [show (1 : Int) + (xs.length - 1) = xs.length by omega, wrap (x := xs.length) (by omega) (by omega),
      Int.lt_irrefl, if_false]
  | cons y after ih =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have long : before.length < xs.length := by simp [all]
    have few : before.count y ≤ before.length := List.count_le_length
    have small : 0 ≤ 1 + (m.lookup y).getD 0 ∧ 1 + (m.lookup y).getD 0 < 2147483648 := by
      rw [counts y]; split <;> simp only [Option.getD_some, Option.getD_none] <;> omega
    have here : (xs[before.length]?).getD [] = y := by simp [all]
    have next := ih (before ++ [y]) _ (by simp [all]) (counted counts y) f (by simp at enough; omega)
    rw [run, step]
    simp only [show (1 : Int) + (before.length - 1) = before.length by omega,
      wrap (x := before.length) (by omega) (by omega), Int.ofNat_lt, long, if_true,
      Int.natCast_nonneg, true_and, Int.toNat_natCast, here, wrap small.1 small.2]
    simpa using next

theorem proved : Contract := by
  intro xs fuel enough bound
  simpa [implementation, entry] using visits xs xs [] [] rfl (by intro x; simp) bound fuel enough
