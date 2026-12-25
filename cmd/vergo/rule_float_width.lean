namespace RuleFloat.Float
theorem goodWIDTH : formatWIDTH.Good where
  hidden := by decide
  sign := by decide
  top := ⟨INF / formatWIDTH.hidden, by decide⟩
  one := ⟨ONE / formatWIDTH.hidden, by decide, by decide, by decide +kernel⟩
  nan := by decide
end RuleFloat.Float

namespace RuleFloat.FloatWIDTH
/-- The order of all numbers, as in Float.rank. It is 0 for 0 and -0. -/
def rank (a : BitVec WIDTH) : Int := Float.rk Float.formatWIDTH a.toNat

/-- The bits without the sign. A NaN is larger than infinity, INF. -/
def size (a : BitVec WIDTH) : Int := (a.toNat % SIGN : Nat)

theorem rank_cases (a : BitVec WIDTH) :
    a.toNat < 2 * SIGN ∧ ((a.toNat < SIGN ∧ rank a = a.toNat) ∨ (SIGN ≤ a.toNat ∧ rank a = SIGN - a.toNat)) :=
  ⟨a.isLt, Float.rk_cases Float.formatWIDTH a.toNat⟩

theorem size_facts (a : BitVec WIDTH) : 0 ≤ size a ∧ rank a ≤ size a ∧ -rank a ≤ size a := by
  have := rank_cases a; unfold size; omega
theorem size_plus {a : BitVec WIDTH} (h : 0 ≤ rank a) : size a = rank a := by
  have := rank_cases a; unfold size; omega
theorem size_minus {a : BitVec WIDTH} (h : ¬0 ≤ rank a) : size a = -rank a := by
  have := rank_cases a; unfold size; omega

theorem abs_facts (a : BitVec WIDTH) : rank (a &&& ~~~SIGN) = size a ∧ size (a &&& ~~~SIGN) = size a ∧
    ((0 ≤ rank a ∧ size a = rank a) ∨ (rank a ≤ 0 ∧ size a = -rank a)) := by
  have m : (~~~SIGN : BitVec WIDTH).toNat = 2 ^ (WIDTH - 1) - 1 := by decide
  have h : (a &&& ~~~SIGN).toNat = a.toNat % SIGN := by
    rw [BitVec.toNat_and, m, Nat.and_two_pow_sub_one_eq_mod]
  have c := rank_cases (a &&& ~~~SIGN)
  have d := rank_cases a
  unfold size
  rw [h] at c ⊢
  exact ⟨by omega, by omega, by omega⟩

theorem rank_zero (a : BitVec WIDTH) : rank a = 0 ↔ a.toNat % SIGN = 0 := by
  have := rank_cases a; omega

theorem neg_facts (a : BitVec WIDTH) : rank (SIGN + a) = -rank a ∧ size (SIGN + a) = size a := by
  have h := a.isLt
  have e : (SIGN + a : BitVec WIDTH).toNat = (SIGN + a.toNat) % 2 ^ WIDTH := BitVec.toNat_add ..
  unfold rank Float.rk size
  rw [e]
  simp only [Float.formatWIDTH]
  split <;> split <;> omega

theorem toNat_mul (a b : BitVec WIDTH) : (mul a b).toNat = Float.mul Float.formatWIDTH a.toNat b.toNat :=
  Nat.mod_eq_of_lt (Float.mul_signed Float.goodWIDTH a.toNat b.toNat).2.1
theorem toNat_div (a b : BitVec WIDTH) : (div a b).toNat = Float.div Float.formatWIDTH a.toNat b.toNat :=
  Nat.mod_eq_of_lt (Float.div_signed Float.goodWIDTH a.toNat b.toNat).2.1
theorem toNat_add (a b : BitVec WIDTH) : (add a b).toNat = Float.add Float.formatWIDTH a.toNat b.toNat :=
  Nat.mod_eq_of_lt (Float.add_lt Float.goodWIDTH a.isLt b.isLt)

/-- What a product says. ONE is the number 1. -/
theorem mul_facts (a b : BitVec WIDTH) :
    (INF < size (mul a b) ↔ INF < size a ∨ INF < size b ∨ (size a = INF ∧ rank b = 0) ∨ (rank a = 0 ∧ size b = INF)) ∧
    (size (mul a b) ≤ INF →
      (0 ≤ rank a → 0 ≤ rank b → 0 ≤ rank (mul a b)) ∧ (0 ≤ rank a → rank b ≤ 0 → rank (mul a b) ≤ 0) ∧
      (rank a ≤ 0 → 0 ≤ rank b → rank (mul a b) ≤ 0) ∧ (rank a ≤ 0 → rank b ≤ 0 → 0 ≤ rank (mul a b)) ∧
      (size b ≤ ONE → size (mul a b) ≤ size a) ∧ (ONE ≤ size b → size a ≤ size (mul a b)) ∧
      (size a ≤ ONE → size (mul a b) ≤ size b) ∧ (ONE ≤ size a → size b ≤ size (mul a b))) := by
  have h : Float.MulFacts SIGN INF ONE a.toNat b.toNat (mul a b).toNat :=
    toNat_mul a b ▸ Float.mul_facts Float.goodWIDTH (o := ONE) (by decide) (by decide) (by decide +kernel) a.toNat b.toNat
  obtain ⟨_, n, h⟩ := h
  have sa := rank_cases a; have sb := rank_cases b; have s := rank_cases (mul a b)
  have za := rank_zero a; have zb := rank_zero b; have z := rank_zero (mul a b)
  unfold size
  generalize rank a = A at *; generalize rank b = B at *; generalize rank (mul a b) = R at *
  refine ⟨by clear h sa sb s z; omega, fun k => ?_⟩
  obtain ⟨g, c, d, h⟩ := h (by omega)
  refine ⟨?_, ?_, ?_, ?_, by clear g c d n sa sb s za zb z; omega⟩ <;> clear h n k <;>
    rcases sa with ⟨_, sa | sa⟩ <;> rcases sb with ⟨_, sb | sb⟩ <;> omega

theorem div_facts (a b : BitVec WIDTH) :
    (INF < size (div a b) ↔ INF < size a ∨ INF < size b ∨ (size a = INF ∧ size b = INF) ∨ (rank a = 0 ∧ rank b = 0)) ∧
    (size (div a b) ≤ INF →
      (0 ≤ rank a → 0 < rank b → 0 ≤ rank (div a b)) ∧ (0 ≤ rank a → rank b < 0 → rank (div a b) ≤ 0) ∧
      (rank a ≤ 0 → 0 < rank b → rank (div a b) ≤ 0) ∧ (rank a ≤ 0 → rank b < 0 → 0 ≤ rank (div a b)) ∧
      (rank b = 0 → size (div a b) = INF) ∧ (size a = INF → size (div a b) = INF) ∧ (size b = INF → rank (div a b) = 0) ∧
      (ONE ≤ size b → size (div a b) ≤ size a) ∧ (size b ≤ ONE → size a ≤ size (div a b)) ∧
      (size a ≤ size b → size (div a b) ≤ ONE) ∧ (size b ≤ size a → ONE ≤ size (div a b))) := by
  have h : Float.DivFacts SIGN INF ONE a.toNat b.toNat (div a b).toNat :=
    toNat_div a b ▸ Float.div_facts Float.goodWIDTH (o := ONE) (by decide) (by decide) (by decide +kernel) a.toNat b.toNat
  obtain ⟨_, n, h⟩ := h
  have sa := rank_cases a; have sb := rank_cases b; have s := rank_cases (div a b)
  have za := rank_zero a; have zb := rank_zero b; have z := rank_zero (div a b)
  unfold size
  generalize rank a = A at *; generalize rank b = B at *; generalize rank (div a b) = R at *
  refine ⟨by clear h sa sb s z; omega, fun k => ?_⟩
  obtain ⟨g, c, d, i, j, h⟩ := h (by omega)
  refine ⟨?_, ?_, ?_, ?_, by clear g sa sb s za z c d j h n; omega, by clear g sa sb s za z c d i h n zb; omega,
    by clear g sa sb s za c i j h n zb; omega, by clear g c d i j n sa sb s za zb z; omega⟩ <;> clear h n k d i j <;>
    rcases sa with ⟨_, sa | sa⟩ <;> rcases sb with ⟨_, sb | sb⟩ <;> omega

theorem add_facts (a b : BitVec WIDTH) :
    (INF < size (add a b) ↔ INF < size a ∨ INF < size b ∨ (rank a = INF ∧ rank b = -INF) ∨ (rank a = -INF ∧ rank b = INF)) ∧
    (size (add a b) ≤ INF →
      (0 < rank a + rank b → 0 < rank (add a b)) ∧ (rank a + rank b < 0 → rank (add a b) < 0) ∧
      (0 ≤ rank a + rank b → 0 ≤ rank (add a b)) ∧ (rank a + rank b ≤ 0 → rank (add a b) ≤ 0) ∧
      (0 ≤ rank b → rank a ≤ rank (add a b)) ∧ (rank b ≤ 0 → rank (add a b) ≤ rank a) ∧
      (0 ≤ rank a → rank b ≤ rank (add a b)) ∧ (rank a ≤ 0 → rank (add a b) ≤ rank b)) := by
  have h : Float.AddFacts SIGN INF a.toNat b.toNat (add a b).toNat (rank a) (rank b) (rank (add a b)) := by
    unfold rank; rw [toNat_add]; exact Float.add_facts Float.goodWIDTH a.isLt b.isLt
  obtain ⟨_, n, h⟩ := h
  refine ⟨?_, fun k => ?_⟩
  · clear h
    have sa := rank_cases a; have sb := rank_cases b
    unfold size
    generalize rank a = A at *; generalize rank b = B at *
    rcases sa with ⟨_, sa | sa⟩ <;> rcases sb with ⟨_, sb | sb⟩ <;> omega
  · obtain ⟨p, q, r, h⟩ := h (by unfold size at k; omega)
    exact ⟨p, q, by clear h; omega, by clear h; omega, h⟩

theorem rank_ofInt (v : Int) : rank (ofInt v) = Float.rk Float.formatWIDTH (Float.ofInt Float.formatWIDTH v) :=
  congrArg (Float.rk Float.formatWIDTH) (Nat.mod_eq_of_lt (Float.ofInt_facts Float.goodWIDTH v).2.1)

/-- What the conversion of an integer says. No integer of 64 bits is too large. -/
theorem ofInt_facts (v : Int) :
    size (ofInt v) ≤ INF ∧ (0 ≤ v → 0 ≤ rank (ofInt v)) ∧ (v ≤ 0 → rank (ofInt v) ≤ 0) ∧
    (1 ≤ v → ONE ≤ rank (ofInt v)) ∧ (v ≤ -1 → rank (ofInt v) ≤ -ONE) ∧
    (v ≤ 18446744073709551616 → rank (ofInt v) < INF) ∧ (-18446744073709551616 ≤ v → -INF < rank (ofInt v)) := by
  have mono (a b : Int) (h : a ≤ b) : rank (ofInt a) ≤ rank (ofInt b) := by
    rw [rank_ofInt, rank_ofInt]; exact Float.ofInt_mono Float.goodWIDTH h
  have zero : rank (ofInt 0) = 0 := by decide +kernel
  have one : rank (ofInt 1) = ONE := by decide +kernel
  have minus : rank (ofInt (-1)) = -ONE := by decide +kernel
  have top : rank (ofInt 18446744073709551616) < INF := by decide +kernel
  have low : -INF < rank (ofInt (-18446744073709551616)) := by decide +kernel
  refine ⟨?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (Float.ofInt_facts Float.goodWIDTH v).2
    have e : (ofInt v).toNat = Float.ofInt Float.formatWIDTH v := Nat.mod_eq_of_lt this.1
    unfold size
    rw [e]
    exact Int.ofNat_le.2 this.2
  all_goals have := mono _ _ h; omega

/-- Dropping the fraction keeps the order. -/
theorem truncate_order (a b : BitVec WIDTH) (ha : size a < INF) (hb : size b < INF) :
    (rank a ≤ rank b → truncate a ≤ truncate b) ∧ (rank b ≤ rank a → truncate b ≤ truncate a) :=
  ⟨Float.truncate_mono Float.goodWIDTH a.isLt b.isLt (Int.ofNat_lt.1 ha) (Int.ofNat_lt.1 hb),
    Float.truncate_mono Float.goodWIDTH b.isLt a.isLt (Int.ofNat_lt.1 hb) (Int.ofNat_lt.1 ha)⟩

/-- An integer with few enough digits survives. -/
theorem truncate_ofInt (v : Int) (h : -EXACT ≤ v) (h' : v ≤ EXACT) :
    size (ofInt v) < INF ∧ truncate (ofInt v) = v := by
  have t := Float.truncate_ofInt Float.goodWIDTH (by decide) (by decide) (v := v)
    (Nat.lt_of_le_of_lt (show v.natAbs ≤ EXACT by omega) (by decide))
  have e : (ofInt v).toNat = Float.ofInt Float.formatWIDTH v := Nat.mod_eq_of_lt (Float.ofInt_facts Float.goodWIDTH v).2.1
  unfold size truncate
  rw [e]
  exact ⟨Int.ofNat_lt.2 t.2, t.1⟩

/-! ### Two results of the same operation -/

theorem ofInt_order (v w : Int) (_ : size (ofInt v) ≤ INF) (_ : size (ofInt w) ≤ INF) :
    (v ≤ w → rank (ofInt v) ≤ rank (ofInt w)) ∧ (w ≤ v → rank (ofInt w) ≤ rank (ofInt v)) := by
  rw [rank_ofInt, rank_ofInt]
  exact ⟨Float.ofInt_mono Float.goodWIDTH, Float.ofInt_mono Float.goodWIDTH⟩

theorem mul_order (a b c d : BitVec WIDTH) (h : size (mul a b) ≤ INF) (h' : size (mul c d) ≤ INF) :
    (size a ≤ size c → size b ≤ size d → size (mul a b) ≤ size (mul c d)) ∧
    (size c ≤ size a → size d ≤ size b → size (mul c d) ≤ size (mul a b)) ∧
    (size a ≤ size d → size b ≤ size c → size (mul a b) ≤ size (mul c d)) ∧
    (size d ≤ size a → size c ≤ size b → size (mul c d) ≤ size (mul a b)) := by
  have k : Float.MulOrder SIGN INF a.toNat b.toNat (mul a b).toNat c.toNat d.toNat (mul c d).toNat := by
    rw [toNat_mul, toNat_mul]; exact Float.mul_order Float.goodWIDTH _ _ _ _
  unfold size at *
  have := k (by omega) (by omega)
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem div_order (a b c d : BitVec WIDTH) (h : size (div a b) ≤ INF) (h' : size (div c d) ≤ INF) :
    (size a ≤ size c → size d ≤ size b → size (div a b) ≤ size (div c d)) ∧
    (size c ≤ size a → size b ≤ size d → size (div c d) ≤ size (div a b)) := by
  have k : Float.DivOrder SIGN INF a.toNat b.toNat (div a b).toNat c.toNat d.toNat (div c d).toNat := by
    rw [toNat_div, toNat_div]; exact Float.div_order Float.goodWIDTH _ _ _ _
  unfold size at *
  have := k (by omega) (by omega)
  exact ⟨by omega, by omega⟩

theorem add_order (a b c d : BitVec WIDTH) (h : size (add a b) ≤ INF) (h' : size (add c d) ≤ INF) :
    (rank a ≤ rank c → rank b ≤ rank d → rank (add a b) ≤ rank (add c d)) ∧
    (rank c ≤ rank a → rank d ≤ rank b → rank (add c d) ≤ rank (add a b)) ∧
    (rank a ≤ rank d → rank b ≤ rank c → rank (add a b) ≤ rank (add c d)) ∧
    (rank d ≤ rank a → rank c ≤ rank b → rank (add c d) ≤ rank (add a b)) ∧
    (rank a + rank c = 0 → rank b + rank d = 0 → rank (add a b) + rank (add c d) = 0) ∧
    (rank a + rank d = 0 → rank b + rank c = 0 → rank (add a b) + rank (add c d) = 0) := by
  have k : Float.AddOrder SIGN INF (add a b).toNat (add c d).toNat (rank a) (rank b) (rank (add a b))
      (rank c) (rank d) (rank (add c d)) := by
    unfold rank; rw [toNat_add, toNat_add]; exact Float.add_order' Float.goodWIDTH a.isLt b.isLt c.isLt d.isLt
  unfold size at h h'
  have hr : (add a b).toNat % SIGN ≤ INF := by omega
  have hr' : (add c d).toNat % SIGN ≤ INF := by omega
  obtain ⟨p, q, r, s⟩ := k hr hr'
  refine ⟨p, q, r, s, ?_, ?_⟩ <;> clear k p q r s h h' <;> unfold rank <;> rw [toNat_add] at * <;> rw [toNat_add] at *
  · exact Float.add_opposite Float.goodWIDTH a.isLt b.isLt c.isLt d.isLt hr hr'
  · rw [Float.add_comm _ c.toNat] at *
    exact Float.add_opposite Float.goodWIDTH a.isLt b.isLt d.isLt c.isLt hr hr'
end RuleFloat.FloatWIDTH
