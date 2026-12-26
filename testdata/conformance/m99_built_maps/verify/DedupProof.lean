import Contract

private theorem wrap {x : Int} (low : 0 ≤ x) (high : x < 2147483648) :
    (BitVec.ofInt 64 x).toInt = x ∧ (BitVec.ofInt 32 x).toInt = x := by
  simp only [BitVec.toInt_ofInt]
  constructor <;> exact Int.bmod_eq_of_le (by omega) (by omega)

-- The map has the strings that the loop has kept, which are all that it has passed.
private def Kept (before out : List (List (BitVec 8))) (seen : List (List (BitVec 8) × Bool)) : Prop :=
  out.Nodup ∧ (∀ x, x ∈ out ↔ x ∈ before) ∧ ∀ x, (seen.lookup x).getD false = decide (x ∈ before)

private theorem visits (xs after before out : List (List (BitVec 8))) (seen : List (List (BitVec 8) × Bool)) (all : xs = before ++ after)
    (kept : Kept before out seen) (bound : xs.length < 2147483648) (fuel : Nat) (enough : after.length < fuel) :
    ∃ r, run xs fuel out ((before.length : Int) - 1) seen (xs.length : Int) = .done r ∧ r.Nodup ∧ ∀ x, x ∈ r ↔ x ∈ xs := by
  induction after generalizing before out seen fuel with
  | nil =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [List.append_nil] at all
    subst all
    refine ⟨out, ?_, kept.1, kept.2.1⟩
    rw [run, step]
    simp only [show (1 : Int) + (xs.length - 1) = xs.length by omega, wrap (x := xs.length) (by omega) (by omega),
      Int.lt_irrefl, if_false]
  | cons y after ih =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have long : before.length < xs.length := by simp [all]
    have here : (xs[before.length]?).getD [] = y := by simp [all]
    obtain ⟨once, same, seen'⟩ := kept
    rw [run, step]
    simp only [show (1 : Int) + (before.length - 1) = before.length by omega,
      wrap (x := before.length) (by omega) (by omega), Int.ofNat_lt, long, if_true,
      Int.natCast_nonneg, true_and, Int.toNat_natCast, here, seen' y, decide_eq_true_eq]
    by_cases old : y ∈ before
    · have next := ih (before ++ [y]) out seen (by simp [all])
        ⟨once, by intro x; simp [same x]; rintro rfl; exact old,
          by intro x; rw [seen' x]; simp; rintro rfl; exact old⟩ f (by simp at enough; omega)
      simpa [old] using next
    · have next := ih (before ++ [y]) (out ++ [y]) ((y, true) :: seen) (by simp [all])
        ⟨by simp [List.nodup_append, once, same]; rintro x h rfl; exact old h, by intro x; simp [same x],
          by
            intro x
            by_cases e : x = y
            · subst e; simp [List.lookup]
            · have n : (x == y) = false := by simp [e]
              simp [List.lookup, n, seen' x, e]⟩ f (by simp at enough; omega)
      simpa [old] using next

theorem proved : Contract := by
  intro xs fuel enough bound
  simpa [implementation, entry] using visits xs xs [] [] [] rfl ⟨by simp, by simp, by simp⟩ bound fuel enough
