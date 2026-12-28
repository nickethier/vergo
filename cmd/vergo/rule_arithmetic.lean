import Lean

/- Proof steps for the integer arithmetic in Go rules. Linear arithmetic (omega)
   settles sums and comparisons. This module tells it about the operations that
   it does not know: products and quotients of two unknown numbers, results that
   might wrap around, and bit masks. Every fact is an ordinary theorem, so
   nothing here has to be trusted.
   vergo verify compiles this module once for a run and imports it only into
   proofs that the quick attempt in rule_proof.lean does not settle. -/
namespace RuleArithmetic

/-! ### Results that might wrap around -/

theorem toInt_wrap (w : Nat) (x : Int) (hw : 0 < w) (lo : -2 ^ (w - 1) ≤ x)
    (hi : x < 2 ^ (w - 1)) :
    (BitVec.ofInt w x).toInt = x := BitVec.toInt_ofInt_eq_self hw lo hi

theorem toInt_wraps (w : Nat) (x m : Int) (hm : ((2 ^ w : Nat) : Int) = m) :
    ∃ k : Int, (BitVec.ofInt w x).toInt = x - m * k ∧
      -m ≤ 2 * (BitVec.ofInt w x).toInt ∧ 2 * (BitVec.ofInt w x).toInt < m := by
  subst hm
  refine ⟨(x - (BitVec.ofInt w x).toInt) / (2 ^ w : Nat), ?_, ?_, ?_⟩
  · have h : ((2 ^ w : Nat) : Int) ∣ x - (BitVec.ofInt w x).toInt := by
      rw [BitVec.toInt_ofInt]; exact Int.dvd_self_sub_bmod
    rw [Int.mul_ediv_cancel' h]; omega
  · have := BitVec.le_two_mul_toInt (x := BitVec.ofInt w x); simpa using this
  · have := BitVec.two_mul_toInt_lt (x := BitVec.ofInt w x); simpa using this

theorem toInt_nat (w n : Nat) : (BitVec.ofNat w n).toInt = (BitVec.ofInt w (n : Int)).toInt := by
  rw [BitVec.ofInt_natCast]

/-! ### Products -/

theorem mul_low {x y a c : Int} (hx : a ≤ x) (hy : c ≤ y) : a * y + x * c ≤ x * y + a * c := by
  have := Int.mul_nonneg (Int.sub_nonneg.2 hx) (Int.sub_nonneg.2 hy)
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at this; omega

theorem mul_high {x y b c : Int} (hx : x ≤ b) (hy : c ≤ y) : x * y + b * c ≤ b * y + x * c := by
  have := Int.mul_nonneg (Int.sub_nonneg.2 hx) (Int.sub_nonneg.2 hy)
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at this; omega

theorem mul_top {x y b d : Int} (hx : x ≤ b) (hy : y ≤ d) : b * y + x * d ≤ x * y + b * d := by
  have := Int.mul_nonneg (Int.sub_nonneg.2 hx) (Int.sub_nonneg.2 hy)
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at this; omega

theorem mul_step {x y z : Int} (hx : 0 ≤ x) (h : y < z) : x * y + x ≤ x * z := by
  have := Int.mul_le_mul_of_nonneg_left (show y + 1 ≤ z by omega) hx
  rwa [Int.mul_add, Int.mul_one] at this

theorem mul_mono {x y z : Int} (hx : 0 ≤ x) (h : y ≤ z) : x * y ≤ x * z :=
  Int.mul_le_mul_of_nonneg_left h hx

theorem mul_order {x y z : Int} (hx : 0 ≤ x) :
    x * y + x ≤ x * z ∨ (y = z ∧ x * y = x * z) ∨ x * z + x ≤ x * y := by
  rcases Int.lt_trichotomy y z with h | h | h
  · exact .inl (mul_step hx h)
  · exact .inr (.inl ⟨h, h ▸ rfl⟩)
  · exact .inr (.inr (mul_step hx h))

/-! ### Quotients. Go rounds toward zero, as Int.tdiv does. -/

theorem tdiv_pos {x y : Int} (hx : 0 ≤ x) (hy : 0 < y) :
    y * x.tdiv y ≤ x ∧ x < y * x.tdiv y + y ∧ 0 ≤ x.tdiv y ∧ x.tdiv y ≤ x := by
  have := Int.tdiv_add_tmod x y
  have := Int.tmod_nonneg y hx
  have := Int.tmod_lt_of_pos x hy
  exact ⟨by omega, by omega, Int.tdiv_nonneg hx (by omega), Int.tdiv_le_self _ hx⟩

theorem tdiv_neg {x y : Int} (hx : x ≤ 0) (hy : 0 < y) :
    x ≤ y * x.tdiv y ∧ y * x.tdiv y < x + y ∧ x.tdiv y ≤ 0 ∧ x ≤ x.tdiv y := by
  have := tdiv_pos (x := -x) (y := y) (by omega) hy
  rw [Int.neg_tdiv, Int.mul_neg] at this; omega

theorem tdiv_any {x y : Int} (hy : 0 < y) :
    (0 ≤ x ∧ y * x.tdiv y ≤ x ∧ x < y * x.tdiv y + y ∧ 0 ≤ x.tdiv y ∧ x.tdiv y ≤ x) ∨
    (x ≤ 0 ∧ x ≤ y * x.tdiv y ∧ y * x.tdiv y < x + y ∧ x.tdiv y ≤ 0 ∧ x ≤ x.tdiv y) := by
  by_cases hx : 0 ≤ x
  · exact .inl ⟨hx, tdiv_pos hx hy⟩
  · exact .inr ⟨by omega, tdiv_neg (by omega) hy⟩

theorem tdiv_small {x y : Int} (hy : 0 < y) (h : x < y) : x.tdiv y ≤ 0 := by
  by_cases hx : 0 ≤ x
  · rw [Int.tdiv_eq_zero_of_lt hx h]; exact Int.le_refl 0
  · exact (tdiv_neg (by omega) hy).2.2.1

theorem tdiv_scale {a b w : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b ≤ w) : (a * b).tdiv w ≤ a := by
  by_cases hw : w = 0
  · simp [hw, ha]
  · rw [Int.tdiv_eq_ediv_of_nonneg (Int.mul_nonneg ha hb)]
    refine Int.ediv_le_of_le_mul (by omega) (Int.mul_le_mul_of_nonneg_left h ha)

theorem tdiv_scale' {a b w : Int} (hb : 0 ≤ b) (ha : 0 ≤ a) (h : a ≤ w) : (a * b).tdiv w ≤ b := by
  rw [Int.mul_comm]; exact tdiv_scale hb ha h

theorem div_nat (x : Nat) {y : Nat} (hy : 0 < y) : y * (x / y) ≤ x ∧ x < y * (x / y) + y ∧ x / y ≤ x :=
  ⟨Nat.mul_div_le x y, by have := Nat.lt_mul_div_succ x hy; rwa [Nat.mul_succ] at this, Nat.div_le_self x y⟩

theorem mod_nat (x : Nat) {y : Nat} (hy : 0 < y) :
    y * (x / y) + x % y = x ∧ x % y < y ∧ x / y ≤ x :=
  ⟨Nat.div_add_mod x y, Nat.mod_lt x hy, Nat.div_le_self x y⟩

theorem div_scale {a b w : Nat} (h : b ≤ w) : a * b / w ≤ a := by
  by_cases hw : w = 0
  · simp [hw]
  · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm w]; exact Nat.mul_le_mul_left a h)

theorem div_scale' {a b w : Nat} (h : a ≤ w) : a * b / w ≤ b := by
  rw [Nat.mul_comm]; exact div_scale h

theorem div_exact' {a w : Nat} (b : Nat) (h : 0 < w) (e : a = w) : a * b / w = b := by
  subst e; exact Nat.mul_div_cancel_left b h

theorem div_exact (a : Nat) {b w : Nat} (h : 0 < w) (e : b = w) : a * b / w = a := by
  subst e; exact Nat.mul_div_cancel a h

/-! ### Bit masks -/

theorem and_low (x n k : Nat) (hn : n = 2 ^ k - 1) : x &&& n = x % 2 ^ k :=
  hn ▸ Nat.and_two_pow_sub_one_eq_mod x k

theorem and_high (x n w k : Nat) (h : x < 2 ^ w) (hn : n = 2 ^ w - 2 ^ k) (hk : k ≤ w) :
    x &&& n = x - x % 2 ^ k := by
  subst hn
  have hm : 2 ^ w - 2 ^ k = 2 ^ k * (2 ^ (w - k) - 1) := by
    rw [Nat.mul_sub, ← Nat.pow_add, Nat.add_sub_cancel' hk, Nat.mul_one]
  have hx : x - x % 2 ^ k = 2 ^ k * (x / 2 ^ k) := by
    have := Nat.div_add_mod x (2 ^ k); omega
  rw [hm, hx]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  by_cases hi : k ≤ i
  · by_cases hw : i < w
    · have : i - k < w - k := by omega
      simp [hi, this]
    · have : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hi, this]
  · simp [hi]

theorem and_any (x y : Nat) : x &&& y ≤ x ∧ x &&& y ≤ y := ⟨Nat.and_le_left, Nat.and_le_right⟩

theorem or_apart (x y k : Nat) (hy : y < 2 ^ k) (hx : x % 2 ^ k = 0) : x ||| y = x + y := by
  have e : x = x / 2 ^ k * 2 ^ k := by have := Nat.div_add_mod x (2 ^ k); rw [Nat.mul_comm]; omega
  rw [e, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hy]

/-! ### Powers of two, from shifts by an unknown number of bits -/

theorem two_pow_mono {k n : Nat} (h : k ≤ n) : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) h

theorem two_pow_step {k n : Nat} (h : k < n) : 2 * 2 ^ k ≤ 2 ^ n := by
  have := Nat.pow_le_pow_right (n := 2) (by omega) (show k + 1 ≤ n from h); rwa [Nat.pow_succ, Nat.mul_comm] at this

theorem two_pow_range {k n : Nat} (h : k ≤ n) : 1 ≤ 2 ^ k ∧ 2 ^ k ≤ 2 ^ n :=
  ⟨Nat.one_le_two_pow, Nat.pow_le_pow_right (by omega) h⟩

/-! ### Maps -/

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β} :
    ∀ {m : List (α × β)}, m.lookup k = some v → (k, v) ∈ m
  | (a, b) :: m, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i e
      cases h; rw [eq_of_beq e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem lookup_keys {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β} {m : List (α × β)}
    (h : m.lookup k = some v) : 0 < (m.map Prod.fst).eraseDups.length := by
  cases m with
  | nil => cases h
  | cons a m => simp [List.eraseDups_cons]

/-! ### Facts for all keys or indexes -/

/-- `Q` is true for the indexes from `lo` up to `hi`. -/
def Each (lo hi : Int) (Q : Nat → Prop) : Prop := ∀ j : Nat, lo ≤ (j : Int) → (j : Int) < hi → Q j

/-- `Q` is true for some index from `lo` up to `hi`. -/
def Among (lo hi : Int) (Q : Nat → Prop) : Prop := ∃ j : Nat, lo ≤ (j : Int) ∧ (j : Int) < hi ∧ Q j

/-- `P` is true for every key. -/
def Keys {α : Type} (P : α → Prop) : Prop := ∀ k, P k

/-! ### What a map has after a write -/

theorem look_cons {α β : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (a : α) (b : β) (m : List (α × β)) (k : α) :
    ((a, b) :: m).lookup k = if k = a then some b else m.lookup k := by
  simp only [List.lookup]; split <;> rename_i h <;> simp_all

theorem look_filter {α β : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (a : α) (m : List (α × β)) (k : α) :
    (m.filter fun e => !(e.1 == a)).lookup k = if k = a then none else m.lookup k := by
  induction m with
  | nil => simp
  | cons e m ih =>
    obtain ⟨x, y⟩ := e
    by_cases h : x = a
    · subst h; simp only [List.filter, beq_self_eq_true, Bool.not_true, ih, look_cons]; split <;> simp_all
    · have : (x == a) = false := by simp [h]
      simp only [List.filter, this, Bool.not_false, look_cons, ih]; split <;> simp_all

theorem has_cons {α β : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (a : α) (b : β) (m : List (α × β)) (k : α) :
    ((((a, b) :: m).lookup k).isSome = true) = (k = a ∨ (m.lookup k).isSome = true) := by
  rw [look_cons]; split <;> simp_all
theorem has_filter {α β : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (a : α) (m : List (α × β)) (k : α) :
    (((m.filter fun e => !(e.1 == a)).lookup k).isSome = true) = (¬ k = a ∧ (m.lookup k).isSome = true) := by
  rw [look_filter]; split <;> simp_all
theorem has_nil {α β : Type} [BEq α] (k : α) : ((([] : List (α × β)).lookup k).isSome = true) = False := by simp
theorem get_cons {α β : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (a : α) (b : β) (m : List (α × β)) (k : α) (z : β) :
    (((a, b) :: m).lookup k).getD z = if k = a then b else (m.lookup k).getD z := by
  rw [look_cons]; split <;> rfl
theorem get_filter {α β : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (a : α) (m : List (α × β)) (k : α) (z : β) :
    ((m.filter fun e => !(e.1 == a)).lookup k).getD z = if k = a then z else (m.lookup k).getD z := by
  rw [look_filter]; split <;> rfl
theorem get_nil {α β : Type} [BEq α] (k : α) (z : β) : (([] : List (α × β)).lookup k).getD z = z := rfl
theorem get_absent {α β : Type} [BEq α] (m : List (α × β)) (k : α) (z : β) :
    (m.lookup k).isSome = true ∨ (m.lookup k).getD z = z := by cases m.lookup k <;> simp

theorem absent_not_has {α : Type} (x : Option α) : x.isNone = !x.isSome := by cases x <;> rfl

theorem mem_dedup {α : Type} [BEq α] [LawfulBEq α] {a : α} : ∀ {l : List α}, a ∈ l.eraseDups ↔ a ∈ l
  | [] => by simp
  | b :: l => by
    have : (l.filter fun c => !c == b).length < (b :: l).length :=
      Nat.lt_succ_of_le (List.length_filter_le _ _)
    rw [List.eraseDups_cons, List.mem_cons, List.mem_cons, mem_dedup, List.mem_filter]
    by_cases h : a = b <;> simp [h]
termination_by l => l.length

theorem lookup_if {α β : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (k a : α) (b : β) (l : List (α × β)) :
    ((a, b) :: l).lookup k = if k = a then some b else l.lookup k := by
  rw [List.lookup_cons]; split <;> simp_all

theorem lookup_isSome {α β : Type} [BEq α] [LawfulBEq α] {k : α} :
    ∀ {m : List (α × β)}, (m.lookup k).isSome = true ↔ k ∈ m.map Prod.fst
  | [] => by simp
  | (a, b) :: m => by
    rw [List.lookup, List.map_cons, List.mem_cons]
    split
    · rename_i h; simp [eq_of_beq h]
    · rename_i h
      have : k ≠ a := by intro e; simp [e] at h
      simp [this, lookup_isSome]

theorem dedup_filter {α : Type} [BEq α] [LawfulBEq α] (p : α → Bool) : ∀ l : List α, (l.filter p).eraseDups = l.eraseDups.filter p
  | [] => by simp
  | b :: l => by
    have : (l.filter fun c => !c == b).length < (b :: l).length := Nat.lt_succ_of_le (List.length_filter_le _ _)
    have : l.length < (b :: l).length := Nat.lt_succ_self _
    by_cases h : p b
    · rw [List.filter_cons_of_pos h, List.eraseDups_cons, List.eraseDups_cons, List.filter_cons_of_pos h, List.filter_filter,
        ← dedup_filter p (l.filter fun c => !c == b), List.filter_filter]
      congr 3; funext c; exact Bool.and_comm _ _
    · rw [List.filter_cons_of_neg h, List.eraseDups_cons, List.filter_cons_of_neg h, dedup_filter p l, dedup_filter _ l, List.filter_filter]
      congr 1; funext c
      by_cases e : c = b
      · subst e; simp [h]
      · simp [e]
termination_by l => l.length

theorem length_without {α : Type} [BEq α] [LawfulBEq α] (a : α) : ∀ l : List α, l.eraseDups.length =
    (l.eraseDups.filter fun c => !c == a).length + if a ∈ l then 1 else 0
  | [] => by simp
  | b :: l => by
    have : (l.filter fun c => !c == b).length < (b :: l).length := Nat.lt_succ_of_le (List.length_filter_le _ _)
    have ih := length_without a (l.filter fun c => !c == b)
    rw [List.eraseDups_cons, List.length_cons, ih]
    by_cases h : b = a
    · subst h
      simp
    · have h' : ¬ a = b := fun e => h e.symm
      rw [List.filter_cons_of_pos (by simp [h]), List.length_cons]
      simp only [List.mem_cons, h', false_or, List.mem_filter, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, not_false_eq_true, and_true]
      omega
termination_by l => l.length

/-- How many keys a map has. -/
theorem size_cons {α β : Type} [BEq α] [LawfulBEq α] (a : α) (b : β) (m : List (α × β)) :
    (((((a, b) :: m).map Prod.fst).eraseDups.length : Nat) : Int) =
      if (m.lookup a).isSome = true then ((m.map Prod.fst).eraseDups.length : Int) else ((m.map Prod.fst).eraseDups.length : Int) + 1 := by
  have := length_without a (m.map Prod.fst)
  simp only [List.map_cons, List.eraseDups_cons, List.length_cons, dedup_filter, lookup_isSome]
  split <;> simp_all
theorem size_filter {α β : Type} [BEq α] [LawfulBEq α] (a : α) (m : List (α × β)) :
    ((((m.filter fun e => !(e.1 == a)).map Prod.fst).eraseDups.length : Nat) : Int) =
      if (m.lookup a).isSome = true then ((m.map Prod.fst).eraseDups.length : Int) - 1 else ((m.map Prod.fst).eraseDups.length : Int) := by
  have := length_without a (m.map Prod.fst)
  have e : (m.filter fun e => !(e.1 == a)).map Prod.fst = (m.map Prod.fst).filter fun c => !c == a := by
    rw [List.filter_map]; rfl
  simp only [e, dedup_filter, lookup_isSome]
  split <;> simp_all <;> omega
theorem size_nil {α β : Type} [BEq α] : ((([] : List (α × β)).map Prod.fst).eraseDups.length : Nat) = 0 := by simp

/-- A map to which all entries of another one were copied. -/
theorem look_union {α β : Type} [BEq α] (a b : List (α × β)) (k : α) :
    (a ++ b).lookup k = if (a.lookup k).isSome = true then a.lookup k else b.lookup k := by
  induction a with
  | nil => simp
  | cons e a ih =>
    obtain ⟨x, y⟩ := e
    simp only [List.cons_append, List.lookup]
    split
    · simp
    · exact ih
theorem has_union {α β : Type} [BEq α] (a b : List (α × β)) (k : α) :
    (((a ++ b).lookup k).isSome = true) = ((a.lookup k).isSome = true ∨ (b.lookup k).isSome = true) := by
  rw [look_union]; split <;> simp_all
theorem get_union {α β : Type} [BEq α] (a b : List (α × β)) (k : α) (z : β) :
    ((a ++ b).lookup k).getD z = if (a.lookup k).isSome = true then (a.lookup k).getD z else (b.lookup k).getD z := by
  rw [look_union]; split <;> rfl
/-- A list has at least as many different elements as any list of some of them. -/
theorem dedup_subset {α : Type} [BEq α] [LawfulBEq α] : ∀ l l' : List α, (∀ x ∈ l, x ∈ l') → l.eraseDups.length ≤ l'.eraseDups.length
  | [], _, _ => by simp
  | b :: l, l', h => by
    have : (l.filter fun c => !c == b).length < (b :: l).length := Nat.lt_succ_of_le (List.length_filter_le _ _)
    have ih := dedup_subset (l.filter fun c => !c == b) (l'.filter fun c => !c == b) fun x hx => by
      simp only [List.mem_filter] at hx ⊢
      exact ⟨h x (List.mem_cons_of_mem _ hx.1), hx.2⟩
    have whole := length_without b l'
    rw [dedup_filter] at ih
    rw [if_pos (h b List.mem_cons_self)] at whole
    rw [List.eraseDups_cons, List.length_cons, dedup_filter]
    rw [dedup_filter] at ih
    omega
termination_by l => l.length

/-- No two elements of a list without repeated ones are equal. -/
theorem dedup_distinct {α : Type} [BEq α] [LawfulBEq α] : ∀ l : List α, l.eraseDups.Pairwise fun a b => ¬ a = b
  | [] => by simp
  | b :: l => by
    have : (l.filter fun c => !c == b).length < (b :: l).length := Nat.lt_succ_of_le (List.length_filter_le _ _)
    rw [List.eraseDups_cons]
    refine List.pairwise_cons.2 ⟨fun x hx e => ?_, dedup_distinct _⟩
    have := (List.mem_filter.1 (mem_dedup.1 hx)).2
    simp [e] at this
termination_by l => l.length

/-- How many keys a map has to which another one was copied. -/
theorem size_union {α β : Type} [BEq α] [LawfulBEq α] (a b : List (α × β)) :
    (a.map Prod.fst).eraseDups.length ≤ ((a ++ b).map Prod.fst).eraseDups.length ∧
      (b.map Prod.fst).eraseDups.length ≤ ((a ++ b).map Prod.fst).eraseDups.length ∧
      ((a ++ b).map Prod.fst).eraseDups.length ≤ (a.map Prod.fst).eraseDups.length + (b.map Prod.fst).eraseDups.length := by
  refine ⟨dedup_subset _ _ fun x hx => ?_, dedup_subset _ _ fun x hx => ?_, ?_⟩
  · simp only [List.map_append, List.mem_append]; exact .inl hx
  · simp only [List.map_append, List.mem_append]; exact .inr hx
  · induction a with
    | nil => simp
    | cons e a ih =>
      obtain ⟨x, y⟩ := e
      have h := size_cons x y a
      have h' := size_cons x y (a ++ b)
      have u := has_union a b x
      simp only [List.cons_append]
      by_cases p : (a.lookup x).isSome = true
      · rw [if_pos p] at h; rw [if_pos (u ▸ .inl p)] at h'; omega
      · rw [if_neg p] at h; split at h' <;> omega

/-- Look keys up in the maps that the code copied or changed. -/
macro "open_maps" : tactic => `(tactic| simp only [has_cons, has_union, has_filter, has_nil, get_cons, get_union, get_filter, get_nil,
  size_cons, size_filter, size_nil, List.append_nil, List.nil_append, true_or, or_true, false_or, or_false] at *)

/-- The same for maps in a map. An inner map shows only after the key of the outer one is decided. -/
macro "open_inner_maps" : tactic => `(tactic| simp only [has_cons, has_union, has_filter, has_nil, get_cons, get_union, get_filter, get_nil,
  size_cons, size_filter, size_nil, List.append_nil, List.nil_append, true_or, or_true, false_or, or_false,
  eq_self, ↓reduceIte, Bool.false_eq_true] at *)

/-! ### The order of strings

Linear arithmetic knows nothing about strings. The strings that a rule compares
are finitely many, so each one has a rank among them, and comparing the strings
is the same as comparing these numbers. -/

abbrev Bytes := List (BitVec 8)

/-- How many of the strings `s` come before `x`. -/
def rankIn (s : List Bytes) (x : Bytes) : Nat := s.countP (fun y => decide (y < x))

instance : Std.Irrefl (fun x y : BitVec 8 => x < y) := ⟨BitVec.lt_irrefl⟩
instance : Trans (fun x y : BitVec 8 => x < y) (fun x y : BitVec 8 => x < y) (fun x y : BitVec 8 => x < y) := ⟨BitVec.lt_trans⟩
instance : Std.Antisymm (fun x y : BitVec 8 => ¬ x < y) :=
  ⟨fun _ _ h k => BitVec.le_antisymm (BitVec.not_lt.1 k) (BitVec.not_lt.1 h)⟩

theorem text_irrefl (x : Bytes) : ¬ x < x := List.lt_irrefl x

theorem text_trans {x y z : Bytes} (h : x < y) (k : y < z) : x < z := List.lt_trans h k

theorem text_total {x y : Bytes} (h : ¬ x < y) (k : ¬ y < x) : x = y := List.le_antisymm k h

theorem countP_le {p q : Bytes → Bool} : ∀ {s : List Bytes}, (∀ y ∈ s, p y → q y) → s.countP p ≤ s.countP q :=
  fun h => List.countP_mono_left h

theorem countP_lt {p q : Bytes → Bool} {x : Bytes} (px : p x = false) (qx : q x = true) :
    ∀ {s : List Bytes}, x ∈ s → (∀ y ∈ s, p y → q y) → s.countP p < s.countP q
  | a :: s, m, h => by
    have rest := countP_le (s := s) fun y hy => h y (List.mem_cons_of_mem _ hy)
    rcases List.mem_cons.1 m with e | m
    · subst e; simp only [List.countP_cons, px, qx]; simp; omega
    · have := countP_lt px qx m fun y hy => h y (List.mem_cons_of_mem _ hy)
      have := h a List.mem_cons_self
      simp only [List.countP_cons]
      cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

theorem lt_rank (s : List Bytes) {x y : Bytes} (hx : x ∈ s) : x < y ↔ rankIn s x < rankIn s y := by
  have up : ∀ {x y : Bytes}, x < y → ∀ z ∈ s, decide (z < x) → decide (z < y) := by
    intro x y h z _ k
    exact decide_eq_true (text_trans (of_decide_eq_true k) h)
  constructor
  · intro h
    exact countP_lt (decide_eq_false (text_irrefl x)) (decide_eq_true h) hx (up h)
  · intro h
    refine Decidable.byContradiction fun n => ?_
    by_cases k : y < x
    · exact absurd (countP_le (up k)) (Nat.not_le.2 h)
    · rw [text_total n k] at h; exact Nat.lt_irrefl _ h

theorem le_rank (s : List Bytes) {x y : Bytes} (hy : y ∈ s) : x ≤ y ↔ rankIn s x ≤ rankIn s y := by
  rw [← Nat.not_lt, ← lt_rank s hy]; rfl

theorem eq_rank (s : List Bytes) {x y : Bytes} (hx : x ∈ s) (hy : y ∈ s) : x = y ↔ rankIn s x = rankIn s y := by
  constructor
  · intro h; rw [h]
  · intro h; exact text_total (by rw [lt_rank s hx]; omega) (by rw [lt_rank s hy]; omega)

/-! ### Search -/

open Lean Meta Elab Tactic

/-- The closed subterms of `e`, each after the terms it is built from. -/
partial def argsFirst (e : Expr) (out : Array Expr) : Array Expr :=
  if !e.hasLooseBVars && out.contains e then out else
  let out := match e with
    | .app f a => argsFirst a (argsFirst f out)
    | .lam _ t b _ | .forallE _ t b _ => argsFirst b (argsFirst t out)
    | .mdata _ b | .proj _ _ b => argsFirst b out
    | _ => out
  if e.isApp && !e.hasLooseBVars then out.push e else out

/-- The subterms of every hypothesis, newest first, and of the goal. -/
def allTerms : TacticM (Array Expr) := withMainContext do
  let mut out := #[]
  for d in (← getLCtx).decls.toArray.reverse.reduceOption do
    unless d.isImplementationDetail do
      let t ← instantiateMVars d.type
      if ← isProp t then out := argsFirst t out
  return argsFirst (← instantiateMVars (← getMainTarget)) out

def number? (e : Expr) : Option Int := e.int? <|> (e.nat?.map Int.ofNat)

/-- A proof of `p` by linear arithmetic from the hypotheses, if it finds one
quickly. The time for omega can grow exponentially with the hypotheses. -/
def linear? (p : Expr) : TacticM (Option Expr) := withMainContext do
  let saved ← saveState
  let search : TacticM (Option Expr) := do
    let m ← mkFreshExprSyntheticOpaqueMVar p
    let rest ← Tactic.run m.mvarId! (evalTactic (← `(tactic| omega)))
    unless rest.isEmpty do throwError "open goals"
    return some (← instantiateMVars m)
  tryCatchRuntimeEx
    (withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := 2000 * 1000 }) search)
    (fun _ => do saved.restore; return none)

/-- Add what the proof `build` makes proves to the hypotheses. -/
def learn (build : MetaM Expr) : TacticM Unit := withMainContext do
  let proof ← build
  let type ← instantiateMVars (← inferType proof)
  let (_, g) ← (← (← getMainGoal).assert (← mkFreshUserName `fact) type proof).intro1P
  replaceMainGoal [g]

/-- Replace `x` by `y` everywhere, given a way to build a proof of `x = y`. -/
def replaceBy (build : MetaM Expr) : TacticM Unit := do
  let proof ← withMainContext build
  let some (_, x, _) := (← withMainContext do instantiateMVars (← inferType proof)).eq? | return
  learn (pure proof)
  let known ← getMainGoal
  let some eq := (← known.getDecl).lctx.lastDecl | return
  let mut g := known
  for d in (← known.getDecl).lctx do
    unless d.isImplementationDetail || d.fvarId == eq.fvarId do
      let type ← instantiateMVars d.type
      if (type.find? (· == x)).isSome then
        let r ← g.withContext (g.rewrite type eq.toExpr)
        let proof ← g.withContext (mkEqMP r.eqProof d.toExpr)
        let (_, h) ← (← g.assert d.userName r.eNew proof).intro1P
        g ← h.tryClear d.fvarId
  let target ← instantiateMVars (← g.getType)
  if (target.find? (· == x)).isSome then
    let r ← g.withContext (g.rewrite target eq.toExpr)
    g ← g.replaceTargetEq r.eNew r.eqProof
  replaceMainGoal [← g.tryClear eq.fvarId]

def toInteger (e : Expr) : MetaM Expr := do
  if (← whnfR (← inferType e)).isConstOf ``Nat then mkAppOptM ``Nat.cast #[mkConst ``Int, none, e] else return e

/-- The proof for the number closest to `x` among the sorted `ns` that is
provably an upper bound of `x`, or a lower bound. -/
def bound? (upper : Bool) (x : Expr) (ns : Array Int) : TacticM (Option Expr) := do
  let mut (lo, hi) := (0, ns.size)
  let mut best := none
  while lo < hi do
    let mid := (lo + hi) / 2
    let n := toExpr ns[mid]!
    let proof ← linear? (← withMainContext <| mkAppM ``LE.le (if upper then #[x, n] else #[n, x]))
    if proof.isSome then best := proof
    if proof.isSome == upper then hi := mid else lo := mid + 1
  return best

def twoPow (k : Nat) : MetaM Expr := mkAppM ``HPow.hPow #[toExpr 2, toExpr k]

/-- The theorem about the range of `e`, if `e` is what a call to unknown code
returns. The model has both, and this module does not know the model. -/
def answerRange? (e : Expr) : Option Name := do
  let (.str (.str .anonymous "Vergo") name, #[_, _]) := e.getAppFnArgs | none
  if name.startsWith "answerInt" || name == "answerText" then some (.str (.str .anonymous "Vergo") (name ++ "_range")) else none

/-- Whether `e` is a slice that a call to unknown code returns. -/
def isAnswerList (e : Expr) : Bool := e.isApp && e.getAppFn.isConstOf (.str (.str .anonymous "Vergo") "answerList") && e.getAppNumArgs == 5

/-- What the model says about the length and the elements of a slice from unknown
code, with proofs. -/
def answerListFacts (e : Expr) : MetaM (Array (Expr × Expr)) := do
  let known (name : String) : MetaM (Expr × Expr) := do
    let proof := mkAppN (.const (.str (.str .anonymous "Vergo") name) e.getAppFn.constLevels!) e.getAppArgs
    return (← Core.betaReduce (← instantiateMVars (← inferType proof)), proof)
  let size ← known "answerList_size"
  let (each, proof) ← known "answerList_range"
  -- There can be nothing to say about an element.
  let .forallE _ _ (.forallE _ _ good _) _ := each | return #[size]
  return if good.isConstOf ``True then #[size] else #[size, (each, proof)]

/-- Add these facts for each slice from unknown code. -/
def learnAnswerLists (terms : Array Expr) : TacticM Unit := do
  for e in terms do
    if e.hasLooseBVars || !isAnswerList e then continue
    for (type, proof) in ← withMainContext (answerListFacts e) do
      unless (← withMainContext getLCtx).any (·.type == type) do learn (mkExpectedTypeHint proof type)

/-- Whether `e` is an operation that linear arithmetic does not know. -/
def needsFacts (e : Expr) : Bool :=
  match e.getAppFnArgs with
  | (``HMul.hMul, #[.const t _, _, _, _, x, y]) =>
    (t == ``Nat || t == ``Int) && (number? x).isNone && (number? y).isNone
  | (``HDiv.hDiv, #[.const ``Nat _, _, _, _, _, y]) => (number? y).isNone
  | (``Int.tdiv, #[_, _]) | (``Int.tmod, #[_, _]) | (``BitVec.toInt, #[_, _]) => true
  | (``HMod.hMod, #[.const ``Nat _, _, _, _, _, _]) | (``HAnd.hAnd, #[.const ``Nat _, _, _, _, _, _])
  | (``HOr.hOr, #[.const ``Nat _, _, _, _, _, _]) => true
  | (``HPow.hPow, #[.const ``Nat _, .const ``Nat _, _, _, x, y]) => number? x == some 2 && (number? y).isNone
  | _ => (answerRange? e).isSome || isAnswerList e

/-- Say what linear arithmetic needs to know about `e`, whose arguments have
been dealt with. Numbers in `ns` are candidate bounds. -/
def addFacts (e : Expr) (ns : Array Int) : TacticM Unit := withMainContext do
  let zero := toExpr (0 : Int)
  let nonneg (x : Expr) := do linear? (← mkAppM ``LE.le #[zero, x])
  if let some range := answerRange? e then
    learn (mkAppM range #[e.appFn!.appArg!, e.appArg!])
    return
  if isAnswerList e then
    learnAnswerLists #[e]
    return
  match e.getAppFnArgs with
  | (``HMul.hMul, #[t, _, _, _, x, y]) =>
    let nat := t.isConstOf ``Nat
    match x.getAppFnArgs, nat with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]), true => learn (mkAppM ``Nat.add_mul #[a, b, y])
    | (``HAdd.hAdd, #[_, _, _, _, a, b]), false => learn (mkAppM ``Int.add_mul #[a, b, y])
    | (``HSub.hSub, #[_, _, _, _, a, b]), false => learn (mkAppM ``Int.sub_mul #[a, b, y])
    | _, _ => pure ()
    match y.getAppFnArgs, nat with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]), true => learn (mkAppM ``Nat.mul_add #[x, a, b])
    | (``HAdd.hAdd, #[_, _, _, _, a, b]), false => learn (mkAppM ``Int.mul_add #[x, a, b])
    | (``HSub.hSub, #[_, _, _, _, a, b]), false => learn (mkAppM ``Int.mul_sub #[x, a, b])
    | _, _ => pure ()
    let (x, y) := (← toInteger x, ← toInteger y)
    learn (mkAppM ``Int.mul_comm #[y, x])
    let (xl, xu, yl, yu) := (← bound? false x ns, ← bound? true x ns, ← bound? false y ns, ← bound? true y ns)
    if let (some p, some q) := (xl, yl) then learn (mkAppM ``mul_low #[p, q])
    if let (some p, some q) := (xu, yl) then learn (mkAppM ``mul_high #[p, q])
    if let (some p, some q) := (yu, xl) then learn (mkAppM ``mul_high #[p, q])
    if let (some p, some q) := (xu, yu) then learn (mkAppM ``mul_top #[p, q])
  | (``Int.tmod, #[x, y]) => replaceBy (mkAppM ``Int.tmod_def #[x, y])
  | (``Int.tdiv, #[x, y]) =>
    let some hy ← linear? (← mkAppM ``LT.lt #[zero, y]) | return
    if let some h ← linear? (← mkAppM ``LT.lt #[x, y]) then learn (mkAppM ``tdiv_small #[hy, h])
    if let some hx ← nonneg x then learn (mkAppM ``tdiv_pos #[hx, hy])
    else if let some hx ← linear? (← mkAppM ``LE.le #[x, zero]) then learn (mkAppM ``tdiv_neg #[hx, hy])
    else learn (mkAppOptM ``tdiv_any #[x, y, hy])
    if let (``HMul.hMul, #[_, _, _, _, a, b]) := x.getAppFnArgs then
      if (number? y).isNone then
        for (lemm, a, b) in [(``tdiv_scale, a, b), (``tdiv_scale', b, a)] do
          if let (some ha, some hb, some h) := (← nonneg a, ← nonneg b, ← linear? (← mkAppM ``LE.le #[b, y])) then
            learn (mkAppM lemm #[ha, hb, h])
  | (``HDiv.hDiv, #[.const ``Nat _, _, _, _, x, y]) =>
    let some hy ← linear? (← mkAppM ``LT.lt #[toExpr 0, y]) | return
    learn (mkAppM ``div_nat #[x, hy])
    if let (``HMul.hMul, #[_, _, _, _, a, b]) := x.getAppFnArgs then
      for (small, equal, a, b) in [(``div_scale, ``div_exact, a, b), (``div_scale', ``div_exact', b, a)] do
        if let some h ← linear? (← mkEq b y) then learn (mkAppM equal #[a, hy, h])
        else if let some h ← linear? (← mkAppM ``LE.le #[b, y]) then
          learn (mkAppOptM small (if small == ``div_scale then #[a, b, y, h] else #[b, a, y, h]))
  | (``HMod.hMod, #[.const ``Nat _, _, _, _, x, y]) =>
    if (number? y).isSome then
      if let some h ← linear? (← mkAppM ``LT.lt #[x, y]) then replaceBy (mkAppM ``Nat.mod_eq_of_lt #[h])
    else if let some hy ← linear? (← mkAppM ``LT.lt #[toExpr 0, y]) then learn (mkAppM ``mod_nat #[x, hy])
  | (``BitVec.toInt, #[_, b]) =>
    if let (``BitVec.ofNat, #[w, x]) := b.getAppFnArgs then
      return ← replaceBy (mkAppM ``toInt_nat #[w, x])
    let (``BitVec.ofInt, #[w, x]) := b.getAppFnArgs | return
    let some width := w.nat? | return
    if width == 0 then return
    let top : Int := 2 ^ (width - 1)
    match ← linear? (← mkAppM ``LE.le #[toExpr (-top), x]), ← linear? (← mkAppM ``LT.lt #[x, toExpr top]) with
    | some lo, some hi => replaceBy (do mkAppOptM ``toInt_wrap #[w, x, ← mkDecideProof (← mkAppM ``LT.lt #[toExpr 0, w]), lo, hi])
    | _, _ =>
      let m := toExpr (2 ^ width : Int)
      let hm ← mkDecideProof (← mkEq (← toInteger (← twoPow width)) m)
      let h ← mkAppM ``toInt_wraps #[w, x, m, hm]
      let g ← (← getMainGoal).assert (← mkFreshUserName `wraps) (← inferType h) h
      let (h, g) ← g.intro1P
      let #[s] ← g.cases h | return
      replaceMainGoal [s.mvarId]
  | (``HAnd.hAnd, #[.const ``Nat _, _, _, _, x, y]) =>
    learn (mkAppM ``and_any #[x, y])
    let some n ← (evalNat y).run | return
    let low := (n + 1).log2
    if n + 1 == 2 ^ low then
      let h ← mkDecideProof (← mkEq y (← mkAppM ``HSub.hSub #[← twoPow low, toExpr 1]))
      learn (mkAppM ``and_low #[x, y, toExpr low, h])
      return
    let w := n.log2 + 1
    let k := (2 ^ w - n).log2
    unless 2 ^ w - n == 2 ^ k do return
    if let some h ← linear? (← mkAppM ``LT.lt #[x, ← twoPow w]) then
      let mask ← mkDecideProof (← mkEq y (← mkAppM ``HSub.hSub #[← twoPow w, ← twoPow k]))
      let order ← mkDecideProof (← mkAppM ``LE.le #[toExpr k, toExpr w])
      learn (mkAppM ``and_high #[x, y, toExpr w, toExpr k, h, mask, order])
  | (``HPow.hPow, #[_, _, _, _, _, k]) =>
    -- The model limits the distance of a shift to the width of its operand.
    if let (``Min.min, #[_, _, a, b]) := k.getAppFnArgs then
      if let some h ← linear? (← mkAppM ``LE.le #[a, b]) then
        return ← replaceBy (mkAppM ``Nat.min_eq_left #[h])
      if let some h ← linear? (← mkAppM ``LE.le #[b, a]) then
        return ← replaceBy (mkAppM ``Nat.min_eq_right #[h])
    let mut (lo, hi) := (0, 65)
    let mut best := none
    while lo < hi do
      let mid := (lo + hi) / 2
      match ← linear? (← mkAppM ``LE.le #[k, toExpr mid]) with
      | some h => best := some h; hi := mid
      | none => lo := mid + 1
    if let some h := best then learn (mkAppM ``two_pow_range #[h])
  | (``HOr.hOr, #[.const ``Nat _, _, _, _, x, y]) =>
    for (x, y, flip) in [(x, y, false), (y, x, true)] do
      -- Find the lowest bit that y leaves alone, then check that x starts there.
      let mut (lo, hi) := (0, 64)
      let mut small := none
      while lo < hi do
        let k := (lo + hi) / 2
        match ← linear? (← mkAppM ``LT.lt #[y, ← twoPow k]) with
        | some h => small := some (k, h); hi := k
        | none => lo := k + 1
      let some (k, hy) := small | continue
      if let some hx ← linear? (← mkEq (← mkAppM ``HMod.hMod #[x, ← twoPow k]) (toExpr 0)) then
        let sum ← mkAppM ``or_apart #[x, y, toExpr k, hy, hx]
        replaceBy (if flip then do mkAppM ``Eq.trans #[← mkAppM ``Nat.or_comm #[y, x], sum] else pure sum)
        return
  | _ => return

/-- For products with a common factor, say which one is larger. -/
def compareProducts (products : Array (Expr × Expr)) : TacticM Unit := do
  let mut unknown := 0
  for i in [:products.size] do
    for j in [:i] do
      let ((x, y), (x', z)) := (products[i]!, products[j]!)
      unless x == x' do continue
      let some hx ← linear? (← withMainContext <| mkAppM ``LE.le #[toExpr (0 : Int), x]) | continue
      let mut found := false
      for (y, z) in [(y, z), (z, y)] do
        if found then continue
        for (lemm, order) in [(``mul_step, ``LT.lt), (``mul_mono, ``LE.le)] do
          if let some h ← linear? (← withMainContext <| mkAppM order #[y, z]) then
            learn (mkAppM lemm #[hx, h])
            found := true
            break
      unless found || unknown == 3 do
        unknown := unknown + 1
        learn (mkAppOptM ``mul_order #[x, y, z, hx])

/-- Say which of two powers of two is larger. -/
def comparePowers : TacticM Unit := do
  let powers := (← allTerms).filterMap fun e => match e.getAppFnArgs with
    | (``HPow.hPow, #[.const ``Nat _, .const ``Nat _, _, _, x, y]) => if number? x == some 2 && (number? y).isNone then some y else none
    | _ => none
  if powers.size > 6 then return
  for i in [:powers.size] do
    for j in [:i] do
      for (x, y) in [(powers[i]!, powers[j]!), (powers[j]!, powers[i]!)] do
        for (lemm, order) in [(``two_pow_step, ``LT.lt), (``two_pow_mono, ``LE.le)] do
          if let some h ← linear? (← withMainContext <| mkAppM order #[x, y]) then
            learn (mkAppM lemm #[h])
            break

/-- Say how many keys a map can have to which another one was copied. -/
elab "union_sizes" : tactic => do
  for e in ← allTerms do
    if e.hasLooseBVars then continue
    let (``List.eraseDups, #[_, _, keys]) := e.getAppFnArgs | continue
    let (``List.map, #[_, _, _, m]) := keys.getAppFnArgs | continue
    let (``HAppend.hAppend, #[_, _, _, _, a, b]) := m.getAppFnArgs | continue
    learn (mkAppM ``size_union #[a, b])

/-- Whether `e` wraps a number that depends on a product of two unknowns. -/
def wrapsProduct (e : Expr) : Bool :=
  e.isAppOfArity ``BitVec.toInt 2 && (e.find? fun x => x.isAppOfArity ``HMul.hMul 6 &&
    (number? x.appFn!.appArg!).isNone && (number? x.appArg!).isNone).isSome

/-- Whether linear arithmetic shows that the result `e` of a signed operation
does not wrap around. -/
def staysInRange (e : Expr) : TacticM Bool := withMainContext do
  let (``BitVec.toInt, #[_, b]) := e.getAppFnArgs | return true
  let (``BitVec.ofInt, #[w, x]) := b.getAppFnArgs | return true
  let some width := w.nat? | return true
  if width == 0 then return true
  let top : Int := 2 ^ (width - 1)
  return (← linear? (← mkAppM ``LE.le #[toExpr (-top), x])).isSome && (← linear? (← mkAppM ``LT.lt #[x, toExpr top])).isSome

/-- Linear arithmetic treats products, quotients and wrapped results as unknown
numbers. Work from the inside out: replace a result that cannot wrap by its
exact value, and state bounds for the rest.

After a test such as `page <= len(xs)/size`, the product `page*size` cannot wrap
around. Only a comparison with the quotient's product shows that. With `late`,
such a result waits for it. After that, one that may still wrap waits for the
others, because the exact value of those can settle it. -/
def addAllFacts (late : Bool) : TacticM Unit := do
  let mut seen : Std.HashSet Expr := {}
  let mut products : Array (Expr × Expr) := #[]
  let mut waits := late
  let mut later : Std.HashSet Expr := {}
  let mut compared := 0
  for _ in [0:80] do
    let terms ← allTerms
    let open? := fun e => !seen.contains e && needsFacts e
    let next := terms.find? fun e => open? e && !(waits && wrapsProduct e) && !later.contains e
    if next.isNone && waits then
      waits := false
      compared := products.size
      if compared ≤ 12 then compareProducts products
      continue
    if let some e := next then
      if late && wrapsProduct e then
        unless ← staysInRange e do
          later := later.insert e
          continue
    let some e := next <|> terms.find? open? | break
    later := {}
    seen := seen.insert e
    let mut ns : Array Int := #[0, 255, 65535, 2147483647, 4294967295, 9223372036854775807, 18446744073709551615]
    for t in terms do
      if let some n := number? t then
        for n in [n, -n] do unless ns.contains n do ns := ns.push n
    addFacts e (ns.qsort (· < ·))
    if e.isAppOf ``HMul.hMul then
      let (x, y, casted, swapped) ← withMainContext do
        let (x, y) := (← toInteger e.appFn!.appArg!, ← toInteger e.appArg!)
        return (x, y, ← mkAppM ``HMul.hMul #[x, y], ← mkAppM ``HMul.hMul #[y, x])
      seen := (seen.insert casted).insert swapped
      products := (products.push (x, y)).push (y, x)
  if products.size ≤ 12 && products.size != compared then compareProducts products
  comparePowers

elab "add_facts" : tactic => addAllFacts false

/-- A slower second attempt for code that divides. -/
elab "add_late_facts" : tactic => do
  unless (← allTerms).any (·.isAppOfArity ``Int.tdiv 2) do throwError "no quotient"
  addAllFacts true

/-- A proof of the closed proposition `c`, or of its negation, if Lean can
compute which one is true. -/
def decide? (c : Expr) : MetaM (Option (Expr × Bool)) := do
  if c.hasFVar || c.hasExprMVar then return none
  observing? do
    let d ← mkDecide c
    let r ← withAtLeastTransparency .default <| whnf d
    if r.isConstOf ``Bool.true then return (← mkDecideProof c, true)
    if r.isConstOf ``Bool.false then
      let n ← mkAppM ``Not #[c]
      return (← mkDecideProof n, false)
    throwError "not a constant"

/-- Whether `e` contains an `if` or a variable that it binds. -/
def hasIf (e : Expr) : Bool := e.hasLooseBVars || (e.find? (·.isAppOfArity ``ite 5)).isSome

def isText (e : Expr) : MetaM Bool := do
  let .app (.const ``List _) t ← whnfR (← inferType e) | return false
  return t.isAppOf ``BitVec

/-- A proof that `x` is one of the strings `s`. -/
def textMember (x : Expr) : List Expr → MetaM Expr
  | [] => throwError "not in the list"
  | y :: s => do
    let rest ← mkListLit (← inferType x) s
    if x == y then mkAppOptM ``List.mem_cons_self #[none, x, rest]
    else mkAppM ``List.mem_cons_of_mem #[y, ← textMember x s]

/-- The strings that hypotheses and the goal compare by order. -/
def ordered : TacticM (Array Expr) := do
  let mut out := #[]
  let mut equal := #[]
  for e in ← allTerms do
    let (x, y, order) ← match e.getAppFnArgs with
      | (``LT.lt, #[_, _, x, y]) | (``LE.le, #[_, _, x, y]) => pure (x, y, true)
      | (``Eq, #[_, x, y]) => pure (x, y, false)
      | _ => continue
    unless ← withMainContext (isText x) do continue
    if hasIf x || hasIf y then
      if order then throwError "a string is not known yet" else continue
    if order then out := (out.push x).push y else equal := (equal.push x).push y
  if out.isEmpty then throwError "no strings in order"
  return (out ++ equal).foldl (fun xs x => if xs.contains x then xs else xs.push x) #[]

/-- Say what each hypothesis `x = y` or `x ≠ y` about strings means for their
ranks. -/
def equalRanks : TacticM Unit := withMainContext do
  let mut rules := #[]
  let mut facts := #[]
  for d in (← getLCtx).decls.toArray.reduceOption do
    unless d.isImplementationDetail do
      let t := (← instantiateMVars d.type).consumeMData
      if t.isAppOfArity ``Iff 2 && (t.getArg! 1).getAppFnArgs matches (``Eq, #[.const ``Nat _, _, _]) then
        rules := rules.push (d.toExpr, t.getArg! 0)
      else facts := facts.push (d.toExpr, t)
  if rules.isEmpty then return
  for (h, t) in facts do
    let t := t.cleanupAnnotations
    let (c, yes) ← match t.getAppFnArgs with
      | (``Not, #[c]) => pure (c, false)
      | (``Ne, #[a, x, y]) => pure (mkApp3 (mkConst ``Eq t.getAppFn.constLevels!) a x y, false)
      | (``Eq, _) => pure (t, true)
      | _ => continue
    for (r, x) in rules do
      let flipped := match c.getAppFnArgs, x.getAppFnArgs with
        | (``Eq, #[_, a, b]), (``Eq, #[_, a', b']) => a == b' && b == a'
        | _, _ => false
      unless c == x || flipped do continue
      let h ← if !flipped then pure h else if yes then mkAppM ``Eq.symm #[h] else mkAppM ``Ne.symm #[h]
      let fact ← if yes then mkAppM ``Iff.mp #[r, h] else do mkAppM ``mt #[← mkAppM ``Iff.mpr #[r], h]
      let type ← inferType fact
      unless facts.any (·.2 == type) do learn (pure fact)

elab "equal_ranks" : tactic => equalRanks

/-- The equations about strings that `equalRanks` uses. -/
def rankRules : TacticM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) := withMainContext do
  let mut rules := #[]
  for d in (← getLCtx).decls.toArray.reduceOption do
    unless d.isImplementationDetail do
      let t := (← instantiateMVars d.type).consumeMData
      if t.isAppOfArity ``Iff 2 && (t.getArg! 1).getAppFnArgs matches (``Eq, #[.const ``Nat _, _, _]) then
        rules := rules.push (← `(Lean.Parser.Tactic.simpLemma| $(← Term.exprToSyntax d.toExpr):term))
  return rules

/-- Compare the ranks of strings in place of the strings. -/
elab "rank_texts" : tactic => do
  let xs ← ordered
  let mut rules := #[]
  let mut known := #[]
  let equations := (← allTerms).filterMap fun e =>
    if e.isAppOfArity ``Eq 3 then some (e.getArg! 1, e.getArg! 2) else none
  -- An equation between results of an `if` can become one between any two strings.
  let unknown := xs.size ≤ 6 && equations.any fun (x, y) => hasIf x || hasIf y
  let list ← withMainContext do mkListLit (← inferType xs[0]!) xs.toList
  let ins ← xs.mapM fun x => withMainContext <| textMember x xs.toList
  for i in [:xs.size] do
    for j in [:xs.size] do
      let (x, y) := (xs[i]!, xs[j]!)
      let rule (build : MetaM Expr) := withMainContext do Term.exprToSyntax (← build)
      rules := rules.push (← rule (mkAppOptM ``lt_rank #[list, x, y, ins[i]!]))
      rules := rules.push (← rule (mkAppOptM ``le_rank #[list, x, y, ins[j]!]))
      if i < j then
        if unknown || equations.any fun e => e == (x, y) || e == (y, x) then known := known.push (mkAppOptM ``eq_rank #[list, x, y, ins[i]!, ins[j]!])
        -- The order of two constants.
        if !x.hasFVar && !y.hasFVar then
          for (x, y, h) in [(x, y, ins[i]!), (y, x, ins[j]!)] do
            if let some (p, true) ← withMainContext <| decide? (← withMainContext <| mkAppM ``LT.lt #[x, y]) then
              known := known.push (do mkAppM ``Iff.mp #[← mkAppOptM ``lt_rank #[list, x, y, h], p])
  let args ← rules.mapM fun r => `(Lean.Parser.Tactic.simpLemma| $r:term)
  evalTactic (← `(tactic| simp only [gt_iff_lt, ge_iff_le, $args,*] at *))
  for k in known do learn k
  let g ← getMainGoal
  replaceMainGoal [← g.withContext do
    let ranks ← xs.mapM fun x => return { expr := ← mkAppM ``rankIn #[list, x], xName? := some (← mkFreshUserName `rank) }
    let facts ← (← getLCtx).decls.toArray.reduceOption.filterM fun d =>
      if d.isImplementationDetail then return false else isProp d.type
    return (← g.generalizeHyp ranks (facts.map (·.fvarId))).2.2]
  equalRanks
  let equal ← rankRules
  unless equal.isEmpty do evalTactic (← `(tactic| try simp only [$equal,*]))

/-- Replace structs that the rule compares by their fields. -/
elab "open_structs" : tactic => do
  let isStruct (e : Expr) : TacticM Bool := do
    let some n := (← instantiateMVars e).getAppFn.constName? | return false
    return n.getPrefix == `GoRecords
  unless ← (← allTerms).anyM fun e => if e.isAppOfArity ``Eq 3 then isStruct (e.getArg! 0) else pure false do
    throwError "no structs"
  for _ in [0:20] do
    let g ← getMainGoal
    let some d ← g.withContext do (← getLCtx).findDeclM? fun d => do
      if !d.isImplementationDetail && (← isStruct d.type) then return some d else return none | break
    let #[s] ← g.cases d.fvarId | throwError "not a struct"
    replaceMainGoal [s.mvarId]
  let mut rules := #[]
  for e in ← allTerms do
    if e.isAppOfArity ``Eq 3 && (← isStruct (e.getArg! 0)) then
      let some n := (e.getArg! 0).getAppFn.constName? | continue
      let some (.inductInfo { ctors := [c], .. }) := (← getEnv).find? n | continue
      let id := mkIdent (c ++ `injEq)
      unless rules.contains id do rules := rules.push id
  let lemmas ← rules.mapM fun r => `(Lean.Parser.Tactic.simpLemma| $r:ident)
  evalTactic (← `(tactic| simp only [$lemmas,*] at *))

/-- The `if` in `e` that decides first. The ones in its branches may not matter. -/
partial def firstIf? (e : Expr) : Option Expr := do
  let e ← e.find? (fun e => e.isAppOfArity ``ite 5 && !e.hasLooseBVars)
  firstIf? (e.getArg! 1) <|> some e

def nextIf : TacticM (Option Expr) := withMainContext do
  if let some e := firstIf? (← instantiateMVars (← getMainTarget)) then return e
  for d in (← getLCtx).decls.toArray.reduceOption do
    unless d.isImplementationDetail do
      if let some e := firstIf? (← instantiateMVars d.type) then return e
  return none

/-- Split on a condition of an `if` that contains no other `if`. -/
elab "split_if" : tactic => do
  let some e ← nextIf | throwError "no if"
  -- A condition that says nothing about the inputs has one case.
  if let some (h, yes) ← withMainContext <| decide? (e.getArg! 1) then
    let h ← withMainContext <| Term.exprToSyntax h
    if yes then evalTactic (← `(tactic| simp only [if_pos $h] at *))
    else evalTactic (← `(tactic| simp only [if_neg $h] at *))
    return
  let c ← withMainContext <| Term.exprToSyntax (e.getArg! 1)
  evalTactic (← `(tactic| by_cases h : $c))
  let [yes, no] ← getGoals | throwError "no cases"
  let mut left := []
  for (g, pos) in [(yes, true), (no, false)] do
    setGoals [g]
    let h ← g.withContext do
      let some d := (← getLCtx).lastDecl | throwError "no case"
      Term.exprToSyntax d.toExpr
    if pos then evalTactic (← `(tactic| simp only [if_pos $h] at *))
    else evalTactic (← `(tactic| simp only [if_neg $h] at *))
    -- Drop a case that cannot happen before it splits further.
    evalTactic (← `(tactic| (try simp only [ne_eq, reduceCtorEq, not_false_eq_true, not_true_eq_false] at $h:term)))
    evalTactic (← `(tactic| all_goals try simp only [Option.elim_some, Option.elim_none, Bool.false_eq_true, ↓reduceIte]))
    evalTactic (← `(tactic| all_goals equal_ranks))
    evalTactic (← `(tactic| all_goals try (exfalso; omega)))
    left := left ++ (← getGoals)
  setGoals left

theorem getD_set_self (xs : List α) (i : Nat) (x d : α) :
    (xs.set i x)[i]?.getD d = if i < xs.length then x else d := by
  rw [List.getElem?_set_self']; split <;> simp_all

def readsStore (e : Expr) : Bool :=
  e.isAppOfArity ``getElem? 7 && (e.getArg! 5).isAppOfArity ``List.set 4

/-- Replace each read of a list after a store in the goal, by the stored value if
it is the same place and by the older element if it is not. -/
partial def readStores : Nat → TacticM Unit
  | 0 => return
  | n + 1 => do
    let some e := (← instantiateMVars (← getMainTarget)).find? readsStore | return
    let (i, j) := ((e.getArg! 5).getArg! 2, e.getArg! 6)
    if i == j then
      evalTactic (← `(tactic| first | simp only [getD_set_self] | simp only [List.getElem?_set_self']))
      return ← readStores n
    let (x, y) ← withMainContext do return (← Term.exprToSyntax i, ← Term.exprToSyntax j)
    evalTactic (← `(tactic| by_cases same : $x = $y))
    let [yes, no] ← getGoals | throwError "no cases"
    let mut left := []
    for (g, rule) in [(yes, ← `(tactic| simp only [same])), (no, ← `(tactic| simp only [List.getElem?_set_ne same]))] do
      setGoals [g]
      evalTactic rule
      readStores n
      left := left ++ (← getGoals)
    setGoals left

elab "read_stores" : tactic => do
  if ((← instantiateMVars (← getMainTarget)).find? readsStore).isNone then throwError "no store"
  evalTactic (← `(tactic| try simp only [List.length_set]))
  readStores 12

/-- Split on whether a map has a key. An entry that it finds is in the map, so
what the hypotheses say about every entry holds for it. -/
def splitLookups (seen : Std.HashSet Expr) : Nat → TacticM Unit
  | 0 => return
  | n + 1 => do
    let terms ← allTerms
    let some e := terms.find? (fun e => e.isAppOfArity ``List.lookup 5 && !seen.contains e) | return
    let c ← withMainContext <| Term.exprToSyntax e
    evalTactic (← `(tactic| rcases h : $c with _ | v))
    let mut left := []
    for g in ← getGoals do
      setGoals [g]
      let h ← g.withContext do
        let hs := (← getLCtx).foldl (init := none) fun found d =>
          if d.type.isAppOf ``Eq && d.type.appFn!.appArg! == e then some d.toExpr else found
        let some h := hs | throwError "no case"
        return h
      let c ← g.withContext (Term.exprToSyntax h)
      let mem? ← g.withContext <| observing? (mkAppM ``lookup_mem #[h])
      if let some mem := mem? then
        learn (mkAppM ``lookup_keys #[h])
        for d in (← g.getDecl).lctx do
          unless d.isImplementationDetail do
            if (← withMainContext do whnfR d.type).isForall then
              if let some fact ← withMainContext <| observing? (mkAppM' d.toExpr #[(← inferType mem).appArg!, mem]) then
                learn (pure fact)
      evalTactic (← `(tactic| try simp only [$c:term, Option.getD_some, Option.getD_none, Option.isSome_some,
        Option.isSome_none, Bool.false_eq_true, false_and, and_false, true_and, and_true, not_false_eq_true] at *))
      for g in ← getGoals do
        setGoals [g]
        splitLookups (seen.insert e) n
        left := left ++ (← getGoals)
    setGoals left

elab "split_lookups" : tactic => do
  unless (← allTerms).any (·.isAppOfArity ``List.lookup 5) do throwError "no lookup"
  splitLookups {} 6

theorem in_range {α : Type} {P : α → Prop} {l : List α} (h : ∀ x ∈ l, P x) {d : α} (z : P d) (i : Nat) : P ((l[i]?).getD d) := by
  cases e : l[i]? with
  | none => exact z
  | some x => exact h x (List.mem_of_getElem? e)

/-- What rule_loop.lean multiplies the passes left of an outer loop by, to add
those of the loop in it, which are fewer than this. -/
def largeFactor : Nat := 2 ^ 65

/-- Say how large the elements are that a sum or difference uses, which decides
if it can wrap, or how many passes a loop over an element can have. -/
elab "element_ranges" : tactic => do
  let terms ← allTerms
  learnAnswerLists terms
  let wraps := terms.filter fun e => e.isAppOfArity ``BitVec.ofInt 2 || e.isAppOfArity ``HAdd.hAdd 6 &&
    (e.getArg! 4).isAppOfArity ``HMul.hMul 6 && ((e.getArg! 4).getArg! 4).nat? == some largeFactor
  for d in (← withMainContext getLCtx).decls.toArray.reduceOption do
    if d.isImplementationDetail then continue
    let .forallE _ α (.forallE _ mem _ _) _ := d.type | continue
    let (``Membership.mem, #[_, _, _, l, .bvar 0]) := mem.getAppFnArgs | continue
    if l.hasLooseBVars then continue
    for e in terms do
      let (``Option.getD, #[_, get, z]) := e.getAppFnArgs | continue
      let (``GetElem?.getElem?, #[_, _, _, _, _, l', i]) := get.getAppFnArgs | continue
      unless l' == l && wraps.any fun w => (w.find? (· == e)).isSome do continue
      learn do
        let P ← withLocalDeclD `x α fun x => withLocalDeclD `h (mem.instantiate1 x) fun h => do
          mkLambdaFVars #[x] (← instantiateForall d.type #[x, h])
        let zero ← mkDecideProof (← Core.betaReduce (mkApp P z))
        let proof := mkAppN (mkConst ``in_range) #[α, P, l, d.toExpr, z, zero, i]
        mkExpectedTypeHint proof (← Core.betaReduce (mkApp P e))

/-- Prove what is left after every `if` has been split. -/
macro "settle" : tactic => `(tactic| (
  (try simp only [bitvec_to_nat, BitVec.le_def, BitVec.lt_def, BitVec.toNat_eq,
    BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_not,
    BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat, gt_iff_lt, ge_iff_le, ne_eq, Classical.not_not, Nat.reduceMod,
    BitVec.toNat_ofInt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Int.shiftRight_eq_div_pow,
    Nat.reducePow, Int.reducePow] at *) <;>
  (try simp only [Nat.reduceSub, Nat.reduceAdd, Nat.reducePow] at *) <;>
  first
  | omega
  | ((try element_ranges); add_facts; omega)
  | grind
  | (split_lookups <;> first | omega | (add_facts; omega) | grind)
  | (add_late_facts; omega)))

/-! ### Parts of joined texts -/

theorem drop_joined {s x y : List α} {n : Nat} (same : s = x ++ y) (size : n = x.length) : s.drop n = y := by
  subst same size; exact List.drop_left

theorem take_joined {s x y : List α} {n : Nat} (same : s = x ++ y) (size : n = x.length) : s.take n = x := by
  subst same size; exact List.take_left

/-- Settle where a part of a joined text starts. -/
macro "joined_size" : tactic => `(tactic| (
  (try simp only [List.length_append, List.length_cons, List.length_nil]) <;>
  (repeat rw [toInt_wrap _ _ (by decide) (by omega) (by omega)]) <;>
  omega))

/-- The parts of a joined text, from left to right. A constant has one part for
each byte. -/
partial def joinedParts (e : Expr) : Array (Array Expr × Bool) :=
  if e.isAppOfArity ``HAppend.hAppend 6 then joinedParts (e.getArg! 4) ++ joinedParts (e.getArg! 5)
  else match e.listLit? with
  | some (_, bytes) => bytes.toArray.map fun x => (#[x], true)
  | none => #[(#[e], false)]

/-- Join parts again, with one constant for bytes that follow each other. -/
def joinParts (type : Expr) (parts : Array (Array Expr × Bool)) : MetaM Expr := do
  let mut groups : Array (Array Expr × Bool) := #[]
  for (xs, constant) in parts do
    match groups.back? with
    | some (ys, true) => if constant then groups := groups.pop.push (ys ++ xs, true) else groups := groups.push (xs, false)
    | _ => groups := groups.push (xs, constant)
  let texts ← groups.mapM fun (xs, constant) => if constant then mkListLit type xs.toList else return xs[0]!
  if texts.isEmpty then return ← mkListLit type []
  texts[1:].foldlM (fun x y => mkAppM ``HAppend.hAppend #[x, y]) texts[0]!

/-- Read a part of a joined text where the texts in it meet. This turns the
comparison in strings.HasSuffix(a+b, b) into b = b. -/
elab "cut_texts" : tactic => do
  let mut seen : Std.HashSet Expr := {}
  let mut cut := false
  for _ in [0:24] do
    if (← getUnsolvedGoals).isEmpty then return
    let some e := (← allTerms).find? (fun e => !seen.contains e && !e.hasLooseBVars &&
      (e.isAppOfArity ``List.drop 3 || e.isAppOfArity ``List.take 3)) | break
    seen := seen.insert e
    let parts := joinedParts (e.getArg! 2)
    if parts.size > 40 then continue
    let lemm := mkIdent (if e.isAppOf ``List.drop then ``drop_joined else ``take_joined)
    for i in [0:parts.size + 1] do
      let saved ← saveState
      try
        let (position, whole, x, y) ← withMainContext do
          let join := joinParts (e.getArg! 0)
          return (← Term.exprToSyntax (e.getArg! 1), ← Term.exprToSyntax (e.getArg! 2), ← Term.exprToSyntax (← join parts[:i]), ← Term.exprToSyntax (← join parts[i:]))
        evalTactic (← `(tactic| simp only [$lemm:ident (n := $position) (s := $whole) (x := $x) (y := $y)
          (by simp only [List.append_assoc, List.cons_append, List.append_nil, List.nil_append]) (by joined_size)] at *))
        cut := true
        break
      catch _ => saved.restore
  unless cut do throwError "no part of a joined text"

/-- The bytes of a constant string. -/
def bytes? (t : Expr) : MetaM (Option (List (BitVec 8))) := do
  let some (_, xs) := (← instantiateMVars t).consumeMData.listLit? | return none
  let mut out := []
  for x in xs do
    let some ⟨_, x⟩ ← getBitVecValue? x | return none
    out := BitVec.ofNat 8 x.toNat :: out
  return some out.reverse

end RuleArithmetic
