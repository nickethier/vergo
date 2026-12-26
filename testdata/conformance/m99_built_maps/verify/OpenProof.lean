import Contract

private abbrev Name := List (BitVec 8)

private theorem wrap {x : Int} (low : 0 ≤ x) (high : x < 2147483648) :
    (BitVec.ofInt 64 x).toInt = x ∧ (BitVec.ofInt 32 x).toInt = x := by
  simp only [BitVec.toInt_ofInt]
  constructor <;> exact Int.bmod_eq_of_le (by omega) (by omega)

private def Has (present : Name → Prop) [DecidablePred present] (m : List (Name × Bool)) : Prop :=
  ∀ x, m.lookup x = if present x then some true else none

private theorem lookup_filter (m : List (Name × Bool)) (y x : Name) :
    (m.filter fun entry => !(entry.1 == y)).lookup x = if x = y then none else m.lookup x := by
  induction m with
  | nil => simp
  | cons e m ih =>
    obtain ⟨k, v⟩ := e
    by_cases h : k = y
    · subst h
      by_cases g : x = k
      · subst g; simpa using ih
      · have n : (x == k) = false := by simp [g]
        simp [ih, g, List.lookup, n]
    · by_cases g : x = k
      · subst g; simp [List.lookup, h]
      · have n : (x == k) = false := by simp [g]
        simp [List.lookup, h, n, ih]

private theorem leaves (came left after before : List Name) (present : Name → Prop) [DecidablePred present] (m : List (Name × Bool))
    (all : left = before ++ after) (has : Has (fun x => present x ∧ x ∉ before) m)
    (bound : left.length < 2147483648) (fuel : Nat) (enough : after.length < fuel) :
    ∃ r, run came left fuel true ((before.length : Int) - 1) m (left.length : Int) = .done r ∧
      Has (fun x => present x ∧ x ∉ left) r := by
  induction after generalizing before m fuel with
  | nil =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [List.append_nil] at all
    subst all
    refine ⟨m, ?_, has⟩
    rw [run, step]
    simp only [show (1 : Int) + (left.length - 1) = left.length by omega, wrap (x := left.length) (by omega) (by omega),
      Int.lt_irrefl, if_false, if_true]
  | cons y after ih =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have long : before.length < left.length := by simp [all]
    have here : (left[before.length]?).getD [] = y := by simp [all]
    have next := ih (before ++ [y]) (m.filter fun entry => !(entry.1 == y)) (by simp [all])
      (by
        intro x
        rw [lookup_filter, has x]
        by_cases e : x = y <;> simp [e]) f (by simp at enough; omega)
    rw [run, step]
    simp only [show (1 : Int) + (before.length - 1) = before.length by omega,
      wrap (x := before.length) (by omega) (by omega), Int.ofNat_lt, long, if_true,
      Int.natCast_nonneg, true_and, Int.toNat_natCast, here]
    simpa using next

private theorem comes (came left after before : List Name) (m : List (Name × Bool))
    (all : came = before ++ after) (has : Has (fun x => x ∈ before.reverse.takeWhile (· ≠ [])) m)
    (bound : came.length < 2147483648) (bound' : left.length < 2147483648)
    (fuel : Nat) (enough : after.length + left.length + 1 < fuel) :
    ∃ r, run came left fuel false ((before.length : Int) - 1) m (came.length : Int) = .done r ∧
      Has (fun x => x ∈ came.reverse.takeWhile (· ≠ []) ∧ x ∉ left) r := by
  induction after generalizing before m fuel with
  | nil =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [List.append_nil] at all
    subst all
    have rest := leaves came left left [] (fun x => x ∈ came.reverse.takeWhile (· ≠ [])) m rfl
      (by intro x; simpa using has x) bound' f (by simp at enough; omega)
    rw [run, step]
    simp only [show (1 : Int) + (came.length - 1) = came.length by omega, wrap (x := came.length) (by omega) (by omega),
      Int.lt_irrefl, if_false]
    simpa using rest
  | cons y after ih =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have long : before.length < came.length := by simp [all]
    have here : (came[before.length]?).getD [] = y := by simp [all]
    have next := fun m' has' => ih (before ++ [y]) m' (by simp [all]) has' f (by simp at enough; omega)
    rw [run, step]
    simp only [show (1 : Int) + (before.length - 1) = before.length by omega,
      wrap (x := before.length) (by omega) (by omega), Int.ofNat_lt, long, if_true,
      Int.natCast_nonneg, true_and, Int.toNat_natCast, here]
    by_cases empty : y = []
    · subst empty
      simpa using next [] (by intro x; simp)
    · have := next ((y, true) :: m) (by
        intro x
        by_cases e : x = y
        · subst e; simp [List.lookup, empty]
        · have n : (x == y) = false := by simp [e]
          simp [List.lookup, n, has x, empty, e])
      simpa [empty] using this

theorem proved : Contract := by
  intro came left fuel enough bound bound'
  simpa [implementation, entry, Has] using comes came left came [] [] rfl (by intro x; simp) bound bound' fuel enough
