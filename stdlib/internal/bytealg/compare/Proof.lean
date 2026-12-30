import Contract

theorem int_wrap (w : Nat) (x : Nat) (fits : 2 * Target.intLimit ≤ 2 ^ w) (high : x < Target.intLimit) :
    (BitVec.ofInt w x).toInt = x := by
  have fits : ((2 * Target.intLimit : Nat) : Int) ≤ (2 ^ w : Nat) := by exact_mod_cast fits
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega

instance : Std.Asymm (fun x y : BitVec 8 => x < y) := ⟨fun _ _ => BitVec.lt_asymm⟩
instance : Std.Irrefl (fun x y : BitVec 8 => x < y) := ⟨fun _ => BitVec.lt_irrefl _⟩

def order (a b : List (BitVec 8)) : Int := if a < b then (-1) else (if b < a then 1 else 0)

theorem order_less (a b : List (BitVec 8)) (h : a < b) : order a b = -1 := if_pos h

theorem order_more (a b : List (BitVec 8)) (h : b < a) : order a b = 1 := by
  rw [order, if_neg (List.lt_asymm h), if_pos h]

/-- The loop reaches byte i only if the texts are equal up to there. -/
theorem compare_loop (a b : List (BitVec 8)) (small : a.length < Target.intLimit) (l : Nat) (least : l = min a.length b.length)
    (fuel i : Nat) (inside : i ≤ l) (same : ∀ j, (h : j < i) → a[j]'(by omega) = b[j]'(by omega)) (enough : l - i < fuel) :
    Callee0.Callee0.run a b fuel i l = .done (order a b) := by
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
    rw [Callee0.Callee0.run, Callee0.Callee0.step]
    by_cases more : i < l
    · have ia : i < a.length := by omega
      have ib : i < b.length := by omega
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), show (1 : Int) + i = (i + 1 : Nat) by omega,
        int_wrap _ (i + 1) (by decide) (by omega), Int.toNat_natCast, List.getElem?_eq_getElem ia, List.getElem?_eq_getElem ib,
        Option.getD_some, Option.getD_some]
      by_cases less : a[i] < b[i]
      · rw [if_pos less, order_less a b (List.lt_iff_exists.mpr (.inr ⟨i, ia, ib, same, less⟩))]
      · by_cases greater : a[i] > b[i]
        · rw [if_neg less, if_pos greater,
            order_more a b (List.lt_iff_exists.mpr (.inr ⟨i, ib, ia, fun j h => (same j h).symm, greater⟩))]
        · rw [if_neg less, if_neg greater]
          refine ih (i + 1) (by omega) (fun j h => ?_) (by omega)
          by_cases last : j = i
          · subst last
            exact BitVec.le_antisymm (BitVec.not_lt.mp greater) (BitVec.not_lt.mp less)
          · exact same j (by omega)
    · rw [if_neg (by omega)]
      by_cases shorter : a.length < b.length
      · have lower : a < b := List.lt_iff_exists.mpr (.inl ⟨List.ext_getElem (by simp; omega) fun j h _ => by
          rw [List.getElem_take]; exact same j (by omega), shorter⟩)
        rw [if_pos (by omega), order_less a b lower]
      · by_cases longer : b.length < a.length
        · have higher : b < a := List.lt_iff_exists.mpr (.inl ⟨List.ext_getElem (by simp; omega) fun j h _ => by
            rw [List.getElem_take]; exact (same j (by omega)).symm, longer⟩)
          rw [if_neg (by omega), if_pos (by omega), order_more a b higher]
        · have equal : a = b := List.ext_getElem (by omega) fun j h _ => same j (by omega)
          subst equal
          rw [if_neg (by omega), if_neg (by omega), order, if_neg (List.lt_irrefl a), if_neg (List.lt_irrefl a)]

theorem proved : Contract := by
  intro a b fuel smallA smallB enough
  have := compare_loop a b smallA (min a.length b.length) rfl fuel 0 (by omega) (fun j h => absurd h (Nat.not_lt_zero j)) (by omega)
  unfold _root_.implementation Callee0.implementation Callee0.Callee0.implementation Callee0.Callee0.entry
  by_cases shorter : b.length < a.length
  · rw [Nat.min_eq_right (by omega)] at this
    rw [if_pos (by omega)]
    dsimp only
    rw [show (0 : Int) = (0 : Nat) from rfl, this]
    rfl
  · rw [Nat.min_eq_left (by omega)] at this
    rw [if_neg (by omega)]
    dsimp only
    rw [show (0 : Int) = (0 : Nat) from rfl, this]
    rfl
