/- Facts about rounded arithmetic, for rules that calculate with floating-point
   numbers. They follow from one theorem, round_mono: rounding keeps the order
   of exact results. Every fact is an ordinary theorem about the definitions in
   internal/core/Float.lean and FloatArith.lean, which prove_float.go puts in
   front under another name, so nothing here has to be trusted. A proof about a
   rule uses its own copy of the definitions, and Lean checks that both agree.
   -/
namespace RuleFloat.Float

/-- What the proofs need to know about a format. -/
structure Format.Good (f : Format) : Prop where
  hidden : f.hidden = 2 ^ f.digits
  sign : f.sign = f.inf + f.hidden
  top : ∃ t, 2 ≤ t ∧ f.inf = t * f.hidden
  one : ∃ o, 1 ≤ o ∧ o * f.hidden < f.inf ∧ size f (o * f.hidden) = 2 ^ f.unit
  nan : f.inf < f.nan ∧ f.nan < f.sign

theorem log2_eq {n k : Nat} (low : 2 ^ k ≤ n) (high : n < 2 ^ (k + 1)) : Nat.log2 n = k := by
  have nz : n ≠ 0 := by have := Nat.two_pow_pos k; omega
  have a := (Nat.le_log2 nz).2 low
  have b := (Nat.log2_lt nz).2 high
  omega

theorem log2_zero : Nat.log2 0 = 0 := by unfold Nat.log2; rfl

theorem log2_spec (i n : Nat) : log2 i n = Nat.log2 n := by
  induction i generalizing n with
  | zero =>
    unfold log2
    split
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl
      · exact log2_zero.symm
      · exact (log2_eq (by decide) (by decide)).symm
    · rfl
  | succ i ih =>
    unfold log2
    split
    · next h =>
      rw [ih]
      have pos := Nat.two_pow_pos (2 ^ i)
      have qz : n / 2 ^ 2 ^ i ≠ 0 := by
        have := (Nat.le_div_iff_mul_le (x := 1) (y := n) pos).2 (by omega)
        omega
      symm
      apply log2_eq
      · rw [Nat.pow_add, Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le pos).1 (Nat.log2_self_le qz)
      · have := Nat.lt_log2_self (n := n / 2 ^ 2 ^ i)
        rw [Nat.add_assoc, Nat.pow_add, Nat.mul_comm]
        exact (Nat.div_lt_iff_lt_mul pos).1 this
    · exact ih n

theorem log2_mono {m n : Nat} (h : m ≤ n) : m.log2 ≤ n.log2 := by
  by_cases z : m = 0
  · subst z; simp
  · rw [Nat.le_log2 (by omega)]; exact Nat.le_trans (Nat.log2_self_le z) h

/-- Rounding to a whole number keeps the order of fractions. -/
theorem nearest_mono {a d a' d' : Nat} (hd : 0 < d) (hd' : 0 < d') (h : a * d' ≤ a' * d) :
    nearest a d ≤ nearest a' d' := by
  have q : a / d ≤ a' / d' := by
    rw [Nat.le_div_iff_mul_le hd']
    refine Nat.le_of_mul_le_mul_right ?_ hd
    calc a / d * d' * d = a / d * d * d' := by ac_rfl
      _ ≤ a * d' := Nat.mul_le_mul_right _ (Nat.div_mul_le_self a d)
      _ ≤ a' * d := h
  by_cases s : a / d = a' / d'
  · have r : a % d * d' ≤ a' % d' * d := by
      have e := Nat.div_add_mod a d
      have e' := Nat.div_add_mod a' d'
      rw [← e, ← e', s, Nat.add_mul, Nat.add_mul] at h
      have : d * (a' / d') * d' = d' * (a' / d') * d := by ac_rfl
      omega
    have up : d < 2 * (a % d) → d' < 2 * (a' % d') := fun g => by
      refine Nat.lt_of_mul_lt_mul_right (a := d) ?_
      calc d' * d = d * d' := Nat.mul_comm ..
        _ < 2 * (a % d) * d' := Nat.mul_lt_mul_of_pos_right g hd'
        _ = 2 * (a % d * d') := Nat.mul_assoc ..
        _ ≤ 2 * (a' % d' * d) := Nat.mul_le_mul_left _ r
        _ = 2 * (a' % d') * d := (Nat.mul_assoc ..).symm
    have tie : 2 * (a % d) = d → d' ≤ 2 * (a' % d') := fun g => by
      refine Nat.le_of_mul_le_mul_right (c := d) ?_ hd
      calc d' * d = d * d' := Nat.mul_comm ..
        _ = 2 * (a % d) * d' := by rw [g]
        _ = 2 * (a % d * d') := Nat.mul_assoc ..
        _ ≤ 2 * (a' % d' * d) := Nat.mul_le_mul_left _ r
        _ = 2 * (a' % d') * d := (Nat.mul_assoc ..).symm
    unfold nearest
    rw [s]
    split <;> split <;> omega
  · unfold nearest
    split <;> split <;> omega

theorem nearest_le {a d c : Nat} (h : a / d < c) : nearest a d ≤ c := by unfold nearest; split <;> omega
theorem le_nearest {a d c : Nat} (h : c ≤ a / d) : c ≤ nearest a d := by unfold nearest; split <;> omega

variable {f : Format}

theorem round_eq (a b : Nat) : round f a b = min f.inf ((log2 12 (a / b) - f.digits) * f.hidden +
    nearest a (b * 2 ^ (log2 12 (a / b) - f.digits))) := by
  unfold round; rw [Nat.mul_comm]

/-- Rounding keeps the order of fractions. -/
theorem round_mono (g : f.Good) {a b a' b' : Nat} (hb : 0 < b) (hb' : 0 < b') (h : a * b' ≤ a' * b) :
    round f a b ≤ round f a' b' := by
  have q : a / b ≤ a' / b' := by
    rw [Nat.le_div_iff_mul_le hb']
    refine Nat.le_of_mul_le_mul_right ?_ hb
    calc a / b * b' * b = a / b * b * b' := by ac_rfl
      _ ≤ a * b' := Nat.mul_le_mul_right _ (Nat.div_mul_le_self a b)
      _ ≤ a' * b := h
  have l := log2_mono q
  simp only [round_eq, log2_spec]
  refine Nat.le_min.2 ⟨Nat.min_le_left .., Nat.le_trans (Nat.min_le_right ..) ?_⟩
  generalize hk : Nat.log2 (a / b) - f.digits = k
  generalize hk' : Nat.log2 (a' / b') - f.digits = k'
  by_cases s : k = k'
  · subst s
    refine Nat.add_le_add_left (nearest_mono (Nat.mul_pos hb (Nat.two_pow_pos k)) (Nat.mul_pos hb' (Nat.two_pow_pos k)) ?_) _
    calc a * (b' * 2 ^ k) = a * b' * 2 ^ k := by ac_rfl
      _ ≤ a' * b * 2 ^ k := Nat.mul_le_mul_right _ h
      _ = a' * (b * 2 ^ k) := by ac_rfl
  · have up : nearest a (b * 2 ^ k) ≤ 2 * f.hidden := by
      apply nearest_le
      rw [← Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)]
      refine Nat.lt_of_lt_of_le (Nat.lt_log2_self (n := a / b)) ?_
      rw [g.hidden, Nat.mul_comm 2, ← Nat.pow_succ, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have low : f.hidden ≤ nearest a' (b' * 2 ^ k') := by
      apply le_nearest
      have nz : a' / b' ≠ 0 := by intro z; rw [z, log2_zero] at hk' l; omega
      rw [← Nat.div_div_eq_div_mul, Nat.le_div_iff_mul_le (Nat.two_pow_pos k'), g.hidden, ← Nat.pow_add]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.log2_self_le nz)
    have step := Nat.mul_le_mul_right f.hidden (show k + 1 ≤ k' by omega)
    rw [Nat.add_mul] at step
    omega

theorem round_le_inf (a b : Nat) : round f a b ≤ f.inf := Nat.min_le_left ..

/-- Rounding does not change a number that the format has. -/
theorem round_size (g : f.Good) {m c : Nat} (hm : m < f.inf) (hc : 0 < c) : round f (size f m * c) c = m := by
  have hp : 0 < f.hidden := g.hidden ▸ Nat.two_pow_pos _
  have e := Nat.div_add_mod m f.hidden
  have r := Nat.mod_lt m hp
  simp only [round_eq, log2_spec, Nat.mul_div_cancel _ hc]
  have exact_ (s k : Nat) : nearest (s * 2 ^ k * c) (c * 2 ^ k) = s := by
    have : s * 2 ^ k * c = c * 2 ^ k * s := by ac_rfl
    have pos := Nat.mul_pos hc (Nat.two_pow_pos k)
    simp only [nearest, this, Nat.mul_mod_right, Nat.mul_div_cancel_left _ pos]
    rw [if_neg (by omega)]
  unfold size
  split
  · next small =>
    have lt : m < 2 ^ (f.digits + 1) := by
      rw [Nat.pow_succ, ← g.hidden, ← e]
      have := Nat.mul_le_mul_left f.hidden small
      omega
    have k : Nat.log2 m - f.digits = 0 := by
      by_cases z : m = 0
      · subst z; simp
      · have := (Nat.log2_lt z).2 lt; omega
    rw [k]
    have := exact_ m 0
    simp only [Nat.pow_zero, Nat.mul_one] at this
    rw [Nat.pow_zero, Nat.mul_one, this]
    omega
  · next big =>
    generalize hk : m / f.hidden - 1 = k at *
    have kk : m / f.hidden = k + 1 := by omega
    have log : Nat.log2 ((f.hidden + m % f.hidden) * 2 ^ k) = f.digits + k := by
      apply log2_eq
      · rw [Nat.pow_add, ← g.hidden]; exact Nat.mul_le_mul_right _ (by omega)
      · rw [show f.digits + k + 1 = (f.digits + 1) + k by omega, Nat.pow_add, Nat.pow_succ, ← g.hidden]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos k)
    rw [log, show f.digits + k - f.digits = k by omega, exact_]
    rw [kk, Nat.mul_add, Nat.mul_comm] at e
    omega

theorem round_le (g : f.Good) {a b m : Nat} (hm : m ≤ f.inf) (hb : 0 < b) (h : a ≤ size f m * b) :
    round f a b ≤ m := by
  by_cases s : m = f.inf
  · exact s ▸ round_le_inf a b
  · rw [← round_size g (show m < f.inf by omega) hb]
    exact round_mono g hb hb (Nat.mul_le_mul_right _ h)

theorem le_round (g : f.Good) {a b m : Nat} (hm : m < f.inf) (hb : 0 < b) (h : size f m * b ≤ a) :
    m ≤ round f a b := by
  rw [← round_size g hm hb]
  exact round_mono g hb hb (Nat.mul_le_mul_right _ h)

theorem size_lt (g : f.Good) {m n : Nat} (hm : m < f.inf) (h : m < n) (hn : n < f.inf) : size f m < size f n := by
  by_cases c : size f n ≤ size f m
  · have := round_mono g (a := size f n * 1) (b := 1) (a' := size f m * 1) (b' := 1) (by decide) (by decide) (by omega)
    rw [round_size g hn (by decide), round_size g hm (by decide)] at this
    omega
  · omega

theorem size_le (g : f.Good) {m n : Nat} (h : m ≤ n) (hn : n < f.inf) : size f m ≤ size f n := by
  by_cases e : m = n
  · subst e; exact Nat.le_refl _
  · exact Nat.le_of_lt (size_lt g (by omega) (by omega) hn)

theorem size_zero : size f 0 = 0 := by simp [size]

/-! ### The size of a product or quotient, without its sign -/

def mulSize (f : Format) (x y : Nat) : Nat :=
  if f.inf < x ∨ f.inf < y then f.nan
  else if x = f.inf ∨ y = f.inf then (if x = 0 ∨ y = 0 then f.nan else f.inf)
  else round f (size f x * size f y) (2 ^ f.unit)

def divSize (f : Format) (x y : Nat) : Nat :=
  if f.inf < x ∨ f.inf < y then f.nan
  else if x = f.inf then (if y = f.inf then f.nan else f.inf)
  else if y = f.inf then 0
  else if y = 0 then (if x = 0 then f.nan else f.inf)
  else round f (size f x * 2 ^ f.unit) (size f y)

theorem Format.Good.inf_pos (g : f.Good) : 0 < f.inf := by
  obtain ⟨o, h, h', _⟩ := g.one; omega

theorem signs_cases (f : Format) (m n : Nat) :
    (signs f m n = 0 ∧ (m < f.sign ↔ n < f.sign)) ∨ (signs f m n = f.sign ∧ ¬(m < f.sign ↔ n < f.sign)) := by
  unfold signs; split <;> simp_all

/-- What the sign and size of a signed result say about its bits. -/
def Signed (f : Format) (m n s r : Nat) : Prop :=
  r % f.sign = s ∧ r < 2 * f.sign ∧ (s ≤ f.inf → (r < f.sign ↔ (m < f.sign ↔ n < f.sign)))

theorem signed_round (g : f.Good) (m n : Nat) {s : Nat} (h : s ≤ f.inf) : Signed f m n s (signs f m n + s) := by
  have := g.nan
  unfold Signed
  rcases signs_cases f m n with ⟨e, c⟩ | ⟨e, c⟩
  · rw [e, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl, by omega, fun _ => ⟨fun _ => c, fun _ => by omega⟩⟩
  · rw [e, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl, by omega, fun _ => ⟨fun _ => by omega, fun k => absurd k c⟩⟩

theorem signed_nan (g : f.Good) (m n : Nat) : Signed f m n f.nan f.nan := by
  have := g.nan
  exact ⟨Nat.mod_eq_of_lt this.2, by omega, by omega⟩

theorem mul_signed (g : f.Good) (m n : Nat) : Signed f m n (mulSize f (m % f.sign) (n % f.sign)) (mul f m n) := by
  unfold mul mulSize
  split
  · exact signed_nan g m n
  split
  · split
    · exact signed_nan g m n
    · exact signed_round g m n (Nat.le_refl _)
  · exact signed_round g m n (round_le_inf ..)

theorem div_signed (g : f.Good) (m n : Nat) : Signed f m n (divSize f (m % f.sign) (n % f.sign)) (div f m n) := by
  unfold div divSize
  rw [Nat.mul_comm (2 ^ f.unit)]
  split
  · exact signed_nan g m n
  split
  · split
    · exact signed_nan g m n
    · exact signed_round g m n (Nat.le_refl _)
  split
  · exact signed_round g m n (Nat.zero_le _)
  split
  · split
    · exact signed_nan g m n
    · exact signed_round g m n (Nat.le_refl _)
  · exact signed_round g m n (round_le_inf ..)

theorem mulSize_nan (g : f.Good) (x y : Nat) :
    f.inf < mulSize f x y ↔ f.inf < x ∨ f.inf < y ∨ (x = f.inf ∧ y = 0) ∨ (x = 0 ∧ y = f.inf) := by
  have := g.nan; have := g.inf_pos; have := round_le_inf (f := f) (size f x * size f y) (2 ^ f.unit)
  unfold mulSize
  split
  · omega
  split
  · split <;> omega
  · omega

theorem divSize_nan (g : f.Good) (x y : Nat) :
    f.inf < divSize f x y ↔ f.inf < x ∨ f.inf < y ∨ (x = f.inf ∧ y = f.inf) ∨ (x = 0 ∧ y = 0) := by
  have := g.nan; have := g.inf_pos; have := round_le_inf (f := f) (size f x * 2 ^ f.unit) (size f y)
  unfold divSize
  split
  · omega
  split
  · split <;> omega
  split
  · omega
  split
  · split <;> omega
  · omega

theorem mulSize_mono (g : f.Good) {x y x' y' : Nat} (hx : x ≤ x') (hy : y ≤ y')
    (h : mulSize f x y ≤ f.inf) (h' : mulSize f x' y' ≤ f.inf) : mulSize f x y ≤ mulSize f x' y' := by
  have nn := mulSize_nan g x' y'
  by_cases i : x' = f.inf ∨ y' = f.inf
  · have : mulSize f x' y' = f.inf := by
      unfold mulSize
      rw [if_neg (by omega), if_pos i, if_neg (by omega)]
    omega
  · unfold mulSize
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg i]
    have pos := Nat.two_pow_pos f.unit
    exact round_mono g pos pos (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (size_le g hx (by omega)) (size_le g hy (by omega))))

theorem size_pos (g : f.Good) {n : Nat} (h : n < f.inf) (z : n ≠ 0) : 0 < size f n := by
  have := size_lt g (m := 0) g.inf_pos (by omega) h
  rwa [size_zero] at this

theorem divSize_mono (g : f.Good) {x y x' y' : Nat} (hx : x ≤ x') (hy : y' ≤ y)
    (h : divSize f x y ≤ f.inf) (h' : divSize f x' y' ≤ f.inf) : divSize f x y ≤ divSize f x' y' := by
  have nn := divSize_nan g x' y'
  have n := divSize_nan g x y
  by_cases i : x' = f.inf ∨ y' = 0
  · have : divSize f x' y' = f.inf := by
      unfold divSize
      rw [if_neg (by omega)]
      split
      · rw [if_neg (by omega)]
      · rw [if_neg (by have := g.inf_pos; omega), if_pos (by omega), if_neg (by omega)]
    omega
  · by_cases j : y = f.inf
    · have : divSize f x y = 0 := by
        unfold divSize
        rw [if_neg (by omega), if_neg (by omega), if_pos j]
      omega
    · unfold divSize
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      refine round_mono g (size_pos g (by omega) (by omega)) (size_pos g (by omega) (by omega)) ?_
      calc size f x * 2 ^ f.unit * size f y' ≤ size f x' * 2 ^ f.unit * size f y :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (size_le g hx (by omega))) (size_le g hy (by omega))

/-- one is the number 1. -/
theorem mulSize_one (g : f.Good) {o x : Nat} (ho : o < f.inf) (o0 : 0 < o) (hs : size f o = 2 ^ f.unit) (hx : x ≤ f.inf) :
    mulSize f x o = x := by
  unfold mulSize
  rw [if_neg (by omega)]
  split
  · rw [if_neg (by have := g.inf_pos; omega)]; omega
  · rw [hs]; exact round_size g (by omega) (Nat.two_pow_pos _)

theorem mulSize_comm (f : Format) (x y : Nat) : mulSize f x y = mulSize f y x := by
  unfold mulSize
  simp only [Nat.mul_comm (size f x), or_comm (a := f.inf < x), or_comm (a := x = f.inf), or_comm (a := x = 0)]

theorem divSize_one (g : f.Good) {o x : Nat} (ho : o < f.inf) (o0 : 0 < o) (hs : size f o = 2 ^ f.unit) (hx : x ≤ f.inf) :
    divSize f x o = x := by
  unfold divSize
  rw [if_neg (by omega)]
  split
  · rw [if_neg (by omega)]; omega
  · rw [if_neg (by omega), if_neg (by omega), hs]; exact round_size g (by omega) (Nat.two_pow_pos _)

theorem divSize_self (g : f.Good) {o x : Nat} (ho : o < f.inf) (hs : size f o = 2 ^ f.unit)
    (hx : x < f.inf) (x0 : 0 < x) : divSize f x x = o := by
  unfold divSize
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.mul_comm, ← hs]
  exact round_size g ho (size_pos g hx (by omega))

/-! ### Sums -/

/-- Rounds a whole number of units, with its sign, to the rank of the result. -/
def rnd (f : Format) (v : Int) : Int := if 0 ≤ v then round f v.toNat 1 else -round f (-v).toNat 1

theorem round_zero (g : f.Good) : round f 0 1 = 0 := by
  have := round_size g (m := 0) (c := 1) g.inf_pos (by decide)
  rwa [size_zero] at this

theorem rnd_mono (g : f.Good) {v w : Int} (h : v ≤ w) : rnd f v ≤ rnd f w := by
  unfold rnd
  split <;> split
  · exact Int.ofNat_le.2 (round_mono g (by decide) (by decide) (by omega))
  · omega
  · omega
  · exact Int.neg_le_neg (Int.ofNat_le.2 (round_mono g (by decide) (by decide) (by omega)))

theorem rnd_bounds (f : Format) (v : Int) : -(f.inf : Int) ≤ rnd f v ∧ rnd f v ≤ f.inf := by
  have := round_le_inf (f := f) v.toNat 1; have := round_le_inf (f := f) (-v).toNat 1
  unfold rnd; split <;> omega

/-- The rank of a number, as in Vergo.Float.rank, but 0 for -0 only through sign. -/
def rk (f : Format) (n : Nat) : Int := if n < f.sign then (n : Int) else (f.sign : Int) - n

theorem value_rk (h : n < 2 * f.sign) :
    value f n = if n < f.sign then (size f n : Int) else -(size f (n - f.sign) : Int) := by
  unfold value
  split
  · rfl
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem rnd_value (g : f.Good) {n : Nat} (h : n < 2 * f.sign) (hn : n % f.sign < f.inf) : rnd f (value f n) = rk f n := by
  rw [value_rk h]
  unfold rnd rk
  split
  · next c =>
    rw [Nat.mod_eq_of_lt c] at hn
    rw [if_pos (by omega), Int.toNat_natCast]
    have := round_size g (c := 1) hn (by decide)
    rw [Nat.mul_one] at this
    rw [this]
  · next c =>
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hn
    have := round_size g (c := 1) hn (by decide)
    rw [Nat.mul_one] at this
    split
    · have z : size f (n - f.sign) = 0 := by omega
      rw [z] at this ⊢
      rw [show (-((0 : Nat) : Int)).toNat = 0 from rfl]
      rw [round_zero g] at this ⊢; omega
    · rw [Int.neg_neg, Int.toNat_natCast, this]; omega

theorem value_mono (g : f.Good) {m n : Nat} (hm : m < 2 * f.sign) (hn : n < 2 * f.sign)
    (fm : m % f.sign < f.inf) (fn : n % f.sign < f.inf) (h : rk f m ≤ rk f n) : value f m ≤ value f n := by
  rw [value_rk hm, value_rk hn]
  unfold rk at h
  by_cases a : m < f.sign <;> by_cases b : n < f.sign <;> simp only [a, b, if_true, if_false] at h ⊢
  · rw [Nat.mod_eq_of_lt b] at fn
    exact Int.ofNat_le.2 (size_le g (by omega) fn)
  · have : m = 0 := by omega
    have : n - f.sign = 0 := by omega
    simp only [*, size_zero]; decide
  · omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at fm
    exact Int.neg_le_neg (Int.ofNat_le.2 (size_le g (by omega) fm))

theorem value_lt (g : f.Good) {m n : Nat} (hm : m < 2 * f.sign) (hn : n < 2 * f.sign)
    (fm : m % f.sign < f.inf) (fn : n % f.sign < f.inf) (h : rk f m < rk f n) : value f m < value f n := by
  by_cases c : value f n ≤ value f m
  · have := rnd_mono g c
    rw [rnd_value g hm fm, rnd_value g hn fn] at this
    omega
  · omega

theorem rnd_pos (g : f.Good) {v : Int} (h : 0 < v) : 0 < rnd f v := by
  have one : 1 < f.inf := by
    obtain ⟨t, h, e⟩ := g.top
    have := Nat.mul_le_mul_right f.hidden h
    have : 0 < f.hidden := g.hidden ▸ Nat.two_pow_pos _
    omega
  have p := Nat.pos_iff_ne_zero.1 (size_pos g one (by decide))
  have s : size f 1 = 1 := by
    unfold size
    have h1 : 1 / f.hidden ≤ 1 := Nat.div_le_self ..
    rw [if_pos h1]
  have r := round_size g (m := 1) (c := 1) one (by decide)
  rw [s] at r
  have := rnd_mono g (show (1 : Int) ≤ v by omega)
  have e : rnd f 1 = 1 := by
    unfold rnd; rw [if_pos (by decide)]; exact congrArg Int.ofNat r
  omega

theorem rnd_neg {v : Int} : rnd f (-v) = -rnd f v ∨ v = 0 := by
  unfold rnd
  by_cases h : v = 0
  · exact .inr h
  · left; split <;> split <;> first | omega | rw [Int.neg_neg]

/-- What a sum says about its bits when neither operand is infinite. -/
theorem add_finite (g : f.Good) {m n : Nat} (fm : m % f.sign < f.inf) (fn : n % f.sign < f.inf) :
    rk f (add f m n) = rnd f (value f m + value f n) ∧ add f m n < 2 * f.sign ∧ add f m n % f.sign ≤ f.inf := by
  have nn := g.nan
  have b := round_le_inf (f := f) (value f m + value f n).toNat 1
  have b' := round_le_inf (f := f) (-(value f m + value f n)).toNat 1
  unfold add
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp only []
  generalize value f m + value f n = v at *
  have z := round_zero g
  split
  · next h =>
    subst h
    have : rnd f 0 = 0 := by unfold rnd; rw [if_pos (by decide)]; exact congrArg Int.ofNat z
    rw [this]; unfold rk
    split
    · rw [if_neg (by omega), Nat.mod_self]; omega
    · rw [if_pos (by omega), Nat.zero_mod]; omega
  split
  · unfold rnd rk
    rw [if_pos (by omega), if_pos (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · unfold rnd rk
    rw [if_neg (by omega), if_neg (by omega), Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega

theorem rk_cases (f : Format) (n : Nat) : (n < f.sign ∧ rk f n = n) ∨ (f.sign ≤ n ∧ rk f n = f.sign - n) := by
  unfold rk; split <;> omega

theorem add_nan (g : f.Good) (m n : Nat) :
    f.inf < add f m n % f.sign ↔ f.inf < m % f.sign ∨ f.inf < n % f.sign ∨
      (m % f.sign = f.inf ∧ n % f.sign = f.inf ∧ m ≠ n) := by
  have nn := g.nan
  by_cases a : m % f.sign < f.inf ∧ n % f.sign < f.inf
  · have := (add_finite g a.1 a.2).2.2; omega
  · unfold add
    split
    · rw [Nat.mod_eq_of_lt nn.2]; omega
    split
    · split
      · rw [Nat.mod_eq_of_lt nn.2]; omega
      · omega
    split
    · omega
    · omega

theorem add_lt (g : f.Good) {m n : Nat} (hm : m < 2 * f.sign) (hn : n < 2 * f.sign) : add f m n < 2 * f.sign := by
  have nn := g.nan
  by_cases a : m % f.sign < f.inf ∧ n % f.sign < f.inf
  · exact (add_finite g a.1 a.2).2.1
  · unfold add
    split
    · omega
    split
    · split <;> omega
    split <;> omega

/-- An infinite operand decides the sum. -/
theorem add_inf {m n : Nat} (hm : m % f.sign ≤ f.inf) (hn : n % f.sign ≤ f.inf)
    (h : ¬(m % f.sign = f.inf ∧ n % f.sign = f.inf ∧ m ≠ n)) :
    (m % f.sign = f.inf → add f m n = m) ∧ (n % f.sign = f.inf → add f m n = n) := by
  unfold add
  rw [if_neg (by omega)]
  constructor <;> intro i
  · rw [if_pos i, if_neg (by omega)]
  · split
    · rw [if_neg (by omega)]; omega
    · rfl

theorem rk_mod {n : Nat} (hn : n < 2 * f.sign) :
    n % f.sign = if n < f.sign then n else n - f.sign := by
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Bounds that a number which is not a NaN keeps. -/
theorem rk_bounds {n : Nat} (hn : n < 2 * f.sign) (h : n % f.sign ≤ f.inf) :
    -(f.inf : Int) ≤ rk f n ∧ rk f n ≤ f.inf ∧ (n % f.sign = f.inf ↔ rk f n = f.inf ∨ rk f n = -(f.inf : Int)) := by
  rw [rk_mod hn] at h ⊢
  unfold rk; split at h <;> split <;> omega

/-- A sum that is a number is rounded, or is its infinite operand. -/
theorem add_cases (g : f.Good) {m n : Nat} (hm : m < 2 * f.sign) (hn : n < 2 * f.sign)
    (h : add f m n % f.sign ≤ f.inf) :
    (m % f.sign < f.inf ∧ n % f.sign < f.inf ∧ rk f (add f m n) = rnd f (value f m + value f n)) ∨
    (rk f m = f.inf ∨ rk f m = -(f.inf : Int)) ∧ rk f (add f m n) = rk f m ∧ rk f n ≠ -rk f m ∨
    (rk f n = f.inf ∨ rk f n = -(f.inf : Int)) ∧ rk f (add f m n) = rk f n ∧ rk f m ≠ -rk f n := by
  have i := (not_congr (add_nan g m n)).1 (by omega)
  have bm := rk_bounds hm (by omega)
  have bn := rk_bounds hn (by omega)
  have e := add_inf (f := f) (m := m) (n := n) (by omega) (by omega) (by omega)
  have p := g.inf_pos
  have cm := rk_cases f m
  have cn := rk_cases f n
  by_cases a : m % f.sign = f.inf
  · refine .inr (.inl ⟨by omega, by rw [e.1 a], fun k => ?_⟩)
    have : m = n := by omega
    subst this; omega
  · by_cases b : n % f.sign = f.inf
    · refine .inr (.inr ⟨by omega, by rw [e.2 b], fun k => ?_⟩); omega
    · exact .inl ⟨by omega, by omega, (add_finite g (by omega) (by omega)).1⟩

theorem add_mono (g : f.Good) {m n m' n' : Nat} (hm : m < 2 * f.sign) (hn : n < 2 * f.sign)
    (hm' : m' < 2 * f.sign) (hn' : n' < 2 * f.sign)
    (h : add f m n % f.sign ≤ f.inf) (h' : add f m' n' % f.sign ≤ f.inf)
    (a : rk f m ≤ rk f m') (b : rk f n ≤ rk f n') : rk f (add f m n) ≤ rk f (add f m' n') := by
  have c := add_cases g hm hn h
  have c' := add_cases g hm' hn' h'
  have r := (rk_bounds (add_lt g hm hn) h)
  have r' := (rk_bounds (add_lt g hm' hn') h')
  have i := (not_congr (add_nan g m n)).1 (by omega)
  have i' := (not_congr (add_nan g m' n')).1 (by omega)
  have bm := rk_bounds hm (by omega)
  have bn := rk_bounds hn (by omega)
  have bm' := rk_bounds hm' (by omega)
  have bn' := rk_bounds hn' (by omega)
  rcases c with ⟨c1, c2, c3⟩ | c <;> rcases c' with ⟨c1', c2', c3'⟩ | c'
  · rw [c3, c3']
    exact rnd_mono g (Int.add_le_add (value_mono g hm hm' c1 c1' a) (value_mono g hn hn' c2 c2' b))
  all_goals
    replace r := And.intro r.1 r.2.1; replace r' := And.intro r'.1 r'.2.1
    generalize rk f (add f m n) = x at *
    generalize rk f (add f m' n') = x' at *
    clear i i' h h' hm hn hm' hn'
    first
    | (rcases c' with ⟨c, d, e⟩ | ⟨c, d, e⟩ <;> omega)
    | (rcases c with ⟨c, d, e⟩ | ⟨c, d, e⟩ <;> omega)
    | (rcases c with ⟨c, d, e⟩ | ⟨c, d, e⟩ <;> rcases c' with ⟨c', d', e'⟩ | ⟨c', d', e'⟩ <;> omega)

/-- The other sign. -/
def flip (f : Format) (n : Nat) : Nat := if n < f.sign then n + f.sign else n - f.sign

theorem flip_facts {n : Nat} (h : n < 2 * f.sign) :
    flip f n < 2 * f.sign ∧ flip f n % f.sign = n % f.sign ∧ rk f (flip f n) = -rk f n ∧
      value f (flip f n) = -value f n := by
  have l : flip f n < 2 * f.sign := by unfold flip; split <;> omega
  refine ⟨l, ?_, ?_, ?_⟩
  · rw [rk_mod l, rk_mod h]; unfold flip; split <;> split <;> omega
  · unfold rk flip; split <;> split <;> omega
  · rw [value_rk l, value_rk h]; unfold flip
    by_cases c : n < f.sign
    · rw [if_pos c, if_neg (by omega), if_pos c, Nat.add_sub_cancel]
    · rw [if_neg c, if_pos (by omega), if_neg c, Int.neg_neg]

/-- The sign of a sum says how the operands compare. -/
theorem add_sign (g : f.Good) {m n : Nat} (hm : m < 2 * f.sign) (hn : n < 2 * f.sign)
    (h : add f m n % f.sign ≤ f.inf) :
    (0 < rk f m + rk f n → 0 < rk f (add f m n)) ∧ (rk f m + rk f n < 0 → rk f (add f m n) < 0) ∧
      (rk f m + rk f n = 0 → rk f (add f m n) = 0) := by
  have p := g.inf_pos
  have i := (not_congr (add_nan g m n)).1 (by omega)
  have bm := rk_bounds hm (by omega)
  have bn := rk_bounds hn (by omega)
  obtain ⟨l, e, r, v⟩ := flip_facts hn
  rcases add_cases g hm hn h with ⟨c1, c2, c3⟩ | c
  · rw [c3]
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
    · have := value_lt g l hm (by omega) c1 (by omega)
      exact rnd_pos g (by omega)
    · have := value_lt g hm l c1 (by omega) (by omega)
      have := rnd_pos g (v := -(value f m + value f n)) (by omega)
      have := rnd_neg (f := f) (v := value f m + value f n)
      omega
    · have := value_mono g hm l c1 (by omega) (by omega)
      have := value_mono g l hm (by omega) c1 (by omega)
      rw [show value f m + value f n = 0 by omega]
      unfold rnd; rw [if_pos (by decide)]; exact congrArg Int.ofNat (round_zero g)
  · clear h i
    generalize rk f (add f m n) = x at *
    omega

/-- Adding zero, a positive or a negative number. -/
theorem add_order (g : f.Good) {m n : Nat} (hm : m < 2 * f.sign) (hn : n < 2 * f.sign)
    (h : add f m n % f.sign ≤ f.inf) :
    (0 ≤ rk f n → rk f m ≤ rk f (add f m n)) ∧ (rk f n ≤ 0 → rk f (add f m n) ≤ rk f m) ∧
    (0 ≤ rk f m → rk f n ≤ rk f (add f m n)) ∧ (rk f m ≤ 0 → rk f (add f m n) ≤ rk f n) := by
  have p := g.inf_pos
  have i := (not_congr (add_nan g m n)).1 (by omega)
  have bm := rk_bounds hm (by omega)
  have bn := rk_bounds hn (by omega)
  have z : value f 0 = 0 := by unfold value; rw [if_pos (by have := g.nan; omega), size_zero]; rfl
  have zr : rk f 0 = 0 := by unfold rk; rw [if_pos (by have := g.nan; omega)]; rfl
  have z0 : (0 : Nat) < 2 * f.sign := by have := g.nan; omega
  have zm : 0 % f.sign < f.inf := by rw [Nat.zero_mod]; exact p
  rcases add_cases g hm hn h with ⟨c1, c2, c3⟩ | c
  · rw [c3, ← rnd_value g hm c1, ← rnd_value g hn c2]
    rw [rnd_value g hm c1, rnd_value g hn c2]
    have a1 := fun k => value_mono g z0 hn zm c2 (zr ▸ k)
    have a2 := fun k => value_mono g hn z0 c2 zm (zr ▸ k)
    have a3 := fun k => value_mono g z0 hm zm c1 (zr ▸ k)
    have a4 := fun k => value_mono g hm z0 c1 zm (zr ▸ k)
    rw [z] at a1 a2 a3 a4
    rw [← rnd_value g hm c1, ← rnd_value g hn c2] at *
    exact ⟨fun k => rnd_mono g (by have := a1 k; omega), fun k => rnd_mono g (by have := a2 k; omega),
      fun k => rnd_mono g (by have := a3 k; omega), fun k => rnd_mono g (by have := a4 k; omega)⟩
  · clear h i
    generalize rk f (add f m n) = x at *
    omega


/-- What a product r of m and n says, where o is the number 1. -/
def MulFacts (S I o m n r : Nat) : Prop :=
  r < 2 * S ∧
  (I < r % S ↔ I < m % S ∨ I < n % S ∨ (m % S = I ∧ n % S = 0) ∨ (m % S = 0 ∧ n % S = I)) ∧
  (r % S ≤ I →
    (r < S ↔ (m < S ↔ n < S)) ∧
    (m % S = 0 → r % S = 0) ∧ (n % S = 0 → r % S = 0) ∧
    (n % S ≤ o → r % S ≤ m % S) ∧ (o ≤ n % S → m % S ≤ r % S) ∧
    (m % S ≤ o → r % S ≤ n % S) ∧ (o ≤ m % S → n % S ≤ r % S))

theorem mulSize_zero (g : f.Good) {x : Nat} (h : mulSize f x 0 ≤ f.inf) : mulSize f x 0 = 0 := by
  have nn := mulSize_nan g x 0
  have := g.inf_pos
  unfold mulSize
  rw [if_neg (by omega), if_neg (by omega), size_zero, Nat.mul_zero]
  have := round_le g (a := 0) (b := 2 ^ f.unit) (m := 0) (by omega) (Nat.two_pow_pos _) (by omega)
  omega

theorem mul_facts (g : f.Good) {o : Nat} (ho : o < f.inf) (o0 : 0 < o) (hs : size f o = 2 ^ f.unit) (m n : Nat) :
    MulFacts f.sign f.inf o m n (mul f m n) := by
  obtain ⟨e, l, s⟩ := mul_signed g m n
  have nn := mulSize_nan g (m % f.sign) (n % f.sign)
  unfold MulFacts
  rw [e]
  refine ⟨l, nn, fun k => ⟨s k, fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩⟩
  · rw [z, mulSize_comm] at k ⊢; exact mulSize_zero g k
  · rw [z] at k ⊢; exact mulSize_zero g k
  · have e := mulSize_one g ho o0 hs (x := m % f.sign) (by omega)
    have := mulSize_mono g (Nat.le_refl (m % f.sign)) z k (by omega)
    omega
  · have e := mulSize_one g ho o0 hs (x := m % f.sign) (by omega)
    have := mulSize_mono g (Nat.le_refl (m % f.sign)) z (by omega) k
    omega
  · have e := mulSize_one g ho o0 hs (x := n % f.sign) (by omega)
    rw [mulSize_comm] at nn k ⊢
    have := mulSize_mono g (Nat.le_refl (n % f.sign)) z k (by omega)
    omega
  · have e := mulSize_one g ho o0 hs (x := n % f.sign) (by omega)
    rw [mulSize_comm] at nn k ⊢
    have := mulSize_mono g (Nat.le_refl (n % f.sign)) z (by omega) k
    omega

/-- What a quotient r of m and n says, where o is the number 1. -/
def DivFacts (S I o m n r : Nat) : Prop :=
  r < 2 * S ∧
  (I < r % S ↔ I < m % S ∨ I < n % S ∨ (m % S = I ∧ n % S = I) ∨ (m % S = 0 ∧ n % S = 0)) ∧
  (r % S ≤ I →
    (r < S ↔ (m < S ↔ n < S)) ∧
    (m % S = 0 → r % S = 0) ∧ (n % S = I → r % S = 0) ∧ (n % S = 0 → r % S = I) ∧ (m % S = I → r % S = I) ∧
    (o ≤ n % S → r % S ≤ m % S) ∧ (n % S ≤ o → m % S ≤ r % S) ∧
    (m % S ≤ n % S → r % S ≤ o) ∧ (n % S ≤ m % S → o ≤ r % S))

theorem div_facts (g : f.Good) {o : Nat} (ho : o < f.inf) (o0 : 0 < o) (hs : size f o = 2 ^ f.unit) (m n : Nat) :
    DivFacts f.sign f.inf o m n (div f m n) := by
  obtain ⟨e, l, s⟩ := div_signed g m n
  have nn := divSize_nan g (m % f.sign) (n % f.sign)
  have ip := g.inf_pos
  unfold DivFacts
  rw [e]
  generalize m % f.sign = x at *
  generalize n % f.sign = y at *
  have top (h : x = f.inf ∨ y = 0) (k : divSize f x y ≤ f.inf) : divSize f x y = f.inf := by
    unfold divSize
    rw [if_neg (by omega)]
    split
    · rw [if_neg (by omega)]
    · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]
  have bot (h : y = f.inf) (k : divSize f x y ≤ f.inf) : divSize f x y = 0 := by
    unfold divSize
    rw [if_neg (by omega), if_neg (by omega), if_pos h]
  have zero (h : x = 0) (k : divSize f x y ≤ f.inf) : divSize f x y = 0 := by
    by_cases i : y = f.inf
    · exact bot i k
    · unfold divSize
      rw [if_neg (by omega), if_neg (by omega), if_neg i, if_neg (by omega), h, size_zero, Nat.zero_mul]
      have := round_le g (a := 0) (b := size f y) (m := 0) (by omega) (size_pos g (by omega) (by omega)) (by omega)
      omega
  refine ⟨l, nn, fun k => ⟨s k, (zero · k), (bot · k), fun z => top (.inr z) k, fun z => top (.inl z) k,
    fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩⟩
  · have e := divSize_one g ho o0 hs (x := x) (by omega)
    have := divSize_mono g (Nat.le_refl x) z k (by omega)
    omega
  · have e := divSize_one g ho o0 hs (x := x) (by omega)
    have := divSize_mono g (Nat.le_refl x) z (by omega) k
    omega
  · by_cases i : y = f.inf
    · have := bot i k; omega
    · by_cases j : y = 0
      · omega
      · have e := divSize_self g ho hs (x := y) (by omega) (by omega)
        have := divSize_mono g z (Nat.le_refl y) k (by omega)
        omega
  · by_cases i : x = f.inf ∨ y = 0
    · have := top i k; omega
    · have e := divSize_self g ho hs (x := y) (by omega) (by omega)
      have := divSize_mono g z (Nat.le_refl y) (by omega) k
      omega

/-- What a sum r of m and n says. M, N and R are the ranks. -/
def AddFacts (S I m n r : Nat) (M N R : Int) : Prop :=
  r < 2 * S ∧
  (I < r % S ↔ I < m % S ∨ I < n % S ∨ (m % S = I ∧ n % S = I ∧ m ≠ n)) ∧
  (r % S ≤ I →
    (0 < M + N → 0 < R) ∧ (M + N < 0 → R < 0) ∧ (M + N = 0 → R = 0) ∧
    (0 ≤ N → M ≤ R) ∧ (N ≤ 0 → R ≤ M) ∧ (0 ≤ M → N ≤ R) ∧ (M ≤ 0 → R ≤ N))

theorem add_facts (g : f.Good) {m n : Nat} (hm : m < 2 * f.sign) (hn : n < 2 * f.sign) :
    AddFacts f.sign f.inf m n (add f m n) (rk f m) (rk f n) (rk f (add f m n)) := by
  refine ⟨add_lt g hm hn, add_nan g m n, fun k => ?_⟩
  obtain ⟨a, b, c⟩ := add_sign g hm hn k
  exact ⟨a, b, c, add_order g hm hn k⟩

/-! ### Two results of the same operation -/

def MulOrder (S I m n r m' n' r' : Nat) : Prop :=
  r % S ≤ I → r' % S ≤ I →
    (m % S ≤ m' % S → n % S ≤ n' % S → r % S ≤ r' % S) ∧ (m' % S ≤ m % S → n' % S ≤ n % S → r' % S ≤ r % S) ∧
    (m % S ≤ n' % S → n % S ≤ m' % S → r % S ≤ r' % S) ∧ (n' % S ≤ m % S → m' % S ≤ n % S → r' % S ≤ r % S)

theorem mul_order (g : f.Good) (m n m' n' : Nat) : MulOrder f.sign f.inf m n (mul f m n) m' n' (mul f m' n') := by
  unfold MulOrder
  rw [(mul_signed g m n).1, (mul_signed g m' n').1]
  intro h h'
  have c := mulSize_comm f (m' % f.sign) (n' % f.sign)
  exact ⟨fun a b => mulSize_mono g a b h h', fun a b => mulSize_mono g a b h' h,
    fun a b => c ▸ mulSize_mono g a b h (c ▸ h'), fun a b => c ▸ mulSize_mono g a b (c ▸ h') h⟩

def DivOrder (S I m n r m' n' r' : Nat) : Prop :=
  r % S ≤ I → r' % S ≤ I →
    (m % S ≤ m' % S → n' % S ≤ n % S → r % S ≤ r' % S) ∧ (m' % S ≤ m % S → n % S ≤ n' % S → r' % S ≤ r % S)

theorem div_order (g : f.Good) (m n m' n' : Nat) : DivOrder f.sign f.inf m n (div f m n) m' n' (div f m' n') := by
  unfold DivOrder
  rw [(div_signed g m n).1, (div_signed g m' n').1]
  intro h h'
  exact ⟨fun a b => divSize_mono g a b h h', fun a b => divSize_mono g a b h' h⟩

theorem add_comm (f : Format) (m n : Nat) : add f m n = add f n m := by
  unfold add
  rw [Int.add_comm]
  simp only [or_comm (a := f.inf < m % f.sign), and_comm (a := m = f.sign)]
  split
  · rfl
  by_cases a : m % f.sign = f.inf <;> by_cases b : n % f.sign = f.inf <;> simp only [a, b, if_true, if_false, true_and, false_and]
  by_cases c : m = n
  · subst c; rfl
  · rw [if_pos c, if_pos (Ne.symm c)]

def AddOrder (S I r r' : Nat) (M N R M' N' R' : Int) : Prop :=
  r % S ≤ I → r' % S ≤ I →
    (M ≤ M' → N ≤ N' → R ≤ R') ∧ (M' ≤ M → N' ≤ N → R' ≤ R) ∧
    (M ≤ N' → N ≤ M' → R ≤ R') ∧ (N' ≤ M → M' ≤ N → R' ≤ R)

theorem add_order' (g : f.Good) {m n m' n' : Nat} (hm : m < 2 * f.sign) (hn : n < 2 * f.sign)
    (hm' : m' < 2 * f.sign) (hn' : n' < 2 * f.sign) :
    AddOrder f.sign f.inf (add f m n) (add f m' n') (rk f m) (rk f n) (rk f (add f m n))
      (rk f m') (rk f n') (rk f (add f m' n')) := by
  intro h h'
  have c := add_comm f m' n'
  exact ⟨add_mono g hm hn hm' hn' h h', add_mono g hm' hn' hm hn h' h,
    c ▸ add_mono g hm hn hn' hm' h (c ▸ h'), c ▸ add_mono g hn' hm' hm hn (c ▸ h') h⟩

/-! ### Conversions -/

/-- The integer v as a multiple of 2^-unit. -/
def units (f : Format) (v : Int) : Int := v * (2 ^ f.unit : Nat)

theorem units_mono {v w : Int} (h : v ≤ w) : units f v ≤ units f w :=
  Int.mul_le_mul_of_nonneg_right h (Int.natCast_nonneg _)

theorem ofInt_facts (g : f.Good) (v : Int) :
    rk f (ofInt f v) = rnd f (units f v) ∧ ofInt f v < 2 * f.sign ∧ ofInt f v % f.sign ≤ f.inf := by
  have nn := g.nan
  have pos : (0 : Int) < ((2 ^ f.unit : Nat) : Int) := by have := Nat.two_pow_pos f.unit; omega
  unfold ofInt units
  rw [Nat.mul_comm _ v.toNat, Nat.mul_comm _ (-v).toNat]
  split
  · next h =>
    have b := round_le_inf (f := f) (v.toNat * 2 ^ f.unit) 1
    have u : (0 : Int) ≤ v * ((2 ^ f.unit : Nat) : Int) := Int.mul_nonneg h (by omega)
    have e : (v * ((2 ^ f.unit : Nat) : Int)).toNat = v.toNat * 2 ^ f.unit := by
      rw [Int.toNat_mul h (by omega), Int.toNat_natCast]
    unfold rk rnd
    rw [if_pos (by omega), if_pos u, e, Nat.mod_eq_of_lt (by omega)]
    omega
  · next h =>
    have b := round_le_inf (f := f) ((-v).toNat * 2 ^ f.unit) 1
    have u : ¬(0 : Int) ≤ v * ((2 ^ f.unit : Nat) : Int) := by
      have := Int.mul_neg_of_neg_of_pos (show v < 0 by omega) pos; omega
    have e : (-(v * ((2 ^ f.unit : Nat) : Int))).toNat = (-v).toNat * 2 ^ f.unit := by
      rw [← Int.neg_mul, Int.toNat_mul (by omega) (by omega), Int.toNat_natCast]
    unfold rk rnd
    rw [if_neg (by omega), if_neg u, e, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega

theorem ofInt_mono (g : f.Good) {v w : Int} (h : v ≤ w) : rk f (ofInt f v) ≤ rk f (ofInt f w) := by
  rw [(ofInt_facts g v).1, (ofInt_facts g w).1]
  exact rnd_mono g (units_mono h)

/-- The size of a converted number. -/
def convertSize (f t : Format) (x : Nat) : Nat :=
  if f.inf < x then t.nan
  else if x = f.inf then t.inf else round t (size f x * 2 ^ t.unit) (2 ^ f.unit)

theorem convertSize_le {t : Format} {x : Nat} (h : x ≤ f.inf) : convertSize f t x ≤ t.inf := by
  unfold convertSize
  rw [if_neg (by omega)]
  split
  · exact Nat.le_refl _
  · exact round_le_inf ..

theorem convert_signed {t : Format} (k : t.Good) (n : Nat) :
    convert f t n % t.sign = convertSize f t (n % f.sign) ∧ convert f t n < 2 * t.sign ∧
      (n % f.sign ≤ f.inf → (convert f t n < t.sign ↔ n < f.sign)) := by
  have nn := k.nan
  unfold convert convertSize
  rw [Nat.mul_comm (2 ^ t.unit)]
  split
  · rw [Nat.mod_eq_of_lt nn.2]; omega
  · have b := round_le_inf (f := t) (size f (n % f.sign) * 2 ^ t.unit) (2 ^ f.unit)
    generalize round t (size f (n % f.sign) * 2 ^ t.unit) (2 ^ f.unit) = r at *
    split
    · split
      · rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · split
      · rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega

theorem convertSize_mono {t : Format} (g : f.Good) (k : t.Good) {x y : Nat} (h : x ≤ y) (hy : y ≤ f.inf) :
    convertSize f t x ≤ convertSize f t y := by
  have l := convertSize_le (f := f) (t := t) (x := x) (by omega)
  by_cases i : y = f.inf
  · have : convertSize f t y = t.inf := by unfold convertSize; rw [if_neg (by omega), if_pos i]
    omega
  · unfold convertSize
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg i]
    exact round_mono k (Nat.two_pow_pos _) (Nat.two_pow_pos _)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (size_le g h (by omega))))

/-! ### Integers without rounding -/

/-- A whole number with few enough digits is one of the format's numbers. -/
theorem size_exact (g : f.Good) (du : f.digits ≤ f.unit) (big : (f.unit + 2) * f.hidden ≤ f.inf)
    {v : Nat} (h0 : v ≠ 0) (h : v < 2 ^ (f.digits + 1)) : ∃ m, m < f.inf ∧ size f m = v * 2 ^ f.unit := by
  have hp : 0 < f.hidden := g.hidden ▸ Nat.two_pow_pos _
  have low := Nat.log2_self_le h0
  have high := Nat.lt_log2_self (n := v)
  have ld : v.log2 ≤ f.digits := by have := (Nat.log2_lt h0).2 h; omega
  generalize v.log2 = l at *
  have s1 : f.hidden ≤ v * 2 ^ (f.digits - l) := by
    rw [g.hidden]
    calc 2 ^ f.digits = 2 ^ l * 2 ^ (f.digits - l) := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_right _ low
  have s2 : v * 2 ^ (f.digits - l) < 2 * f.hidden := by
    rw [g.hidden]
    calc _ < 2 ^ (l + 1) * 2 ^ (f.digits - l) := Nat.mul_lt_mul_of_pos_right high (Nat.two_pow_pos _)
      _ = 2 * 2 ^ f.digits := by rw [← Nat.pow_add, Nat.mul_comm 2, ← Nat.pow_succ]; congr 1; omega
  have e : v * 2 ^ f.unit = v * 2 ^ (f.digits - l) * 2 ^ (f.unit + l - f.digits) := by
    rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  have ku : f.unit + l - f.digits ≤ f.unit := by omega
  rw [e]
  generalize v * 2 ^ (f.digits - l) = s at *
  generalize f.unit + l - f.digits = k at *
  have km := Nat.mul_le_mul_right f.hidden ku
  rw [Nat.add_mul] at big
  have d : (k * f.hidden + s) / f.hidden = k + 1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp]
    have : s / f.hidden = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    omega
  have r : (k * f.hidden + s) % f.hidden = s - f.hidden := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_sub_mod s1, Nat.mod_eq_of_lt (by omega)]
  refine ⟨k * f.hidden + s, by omega, ?_⟩
  unfold size
  rw [d, r]
  split
  · have : k = 0 := by omega
    subst this; simp
  · rw [show f.hidden + (s - f.hidden) = s by omega, show k + 1 - 1 = k by omega]

theorem round_exact (g : f.Good) (du : f.digits ≤ f.unit) (big : (f.unit + 2) * f.hidden ≤ f.inf)
    {v : Nat} (h : v < 2 ^ (f.digits + 1)) :
    round f (v * 2 ^ f.unit) 1 < f.inf ∧ size f (round f (v * 2 ^ f.unit) 1) = v * 2 ^ f.unit := by
  by_cases z : v = 0
  · subst z; rw [Nat.zero_mul, round_zero g]; exact ⟨g.inf_pos, size_zero⟩
  · obtain ⟨m, hm, e⟩ := size_exact g du big z h
    have r := round_size g (c := 1) hm (by decide)
    rw [Nat.mul_one] at r
    rw [← e, r]; exact ⟨hm, rfl⟩

theorem truncate_ofInt (g : f.Good) (du : f.digits ≤ f.unit) (big : (f.unit + 2) * f.hidden ≤ f.inf)
    {v : Int} (h : v.natAbs < 2 ^ (f.digits + 1)) : truncate f (ofInt f v) = v ∧ ofInt f v % f.sign < f.inf := by
  have sg := g.nan
  obtain ⟨lt, e⟩ := round_exact g du big h
  have p := Nat.two_pow_pos f.unit
  unfold ofInt
  rw [Nat.mul_comm _ v.toNat, Nat.mul_comm _ (-v).toNat]
  split
  · next c =>
    rw [show v.toNat = v.natAbs by omega]
    generalize round f (v.natAbs * 2 ^ f.unit) 1 = n at *
    unfold truncate
    rw [if_pos (by omega), e, Nat.mul_div_cancel _ p, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, lt⟩
  · next c =>
    rw [show (-v).toNat = v.natAbs by omega]
    generalize round f (v.natAbs * 2 ^ f.unit) 1 = n at *
    unfold truncate
    rw [if_neg (by omega), Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), e, Nat.mul_div_cancel _ p]
    exact ⟨by omega, lt⟩

theorem truncate_value {n : Nat} : truncate f n = if n < f.sign then (((value f n).toNat / 2 ^ f.unit : Nat) : Int)
    else -(((-value f n).toNat / 2 ^ f.unit : Nat) : Int) := by
  unfold truncate value; split
  · rw [Int.toNat_natCast]
  · rw [Int.neg_neg, Int.toNat_natCast]

/-- Dropping the fraction keeps the order. -/
theorem truncate_mono (g : f.Good) {m n : Nat} (hm : m < 2 * f.sign) (hn : n < 2 * f.sign)
    (fm : m % f.sign < f.inf) (fn : n % f.sign < f.inf) (h : rk f m ≤ rk f n) : truncate f m ≤ truncate f n := by
  have o := value_mono g hm hn fm fn h
  have vm : m < f.sign → 0 ≤ value f m := fun c => by unfold value; rw [if_pos c]; omega
  have wm : ¬m < f.sign → value f m ≤ 0 := fun c => by unfold value; rw [if_neg c]; omega
  have vn : n < f.sign → 0 ≤ value f n := fun c => by unfold value; rw [if_pos c]; omega
  have wn : ¬n < f.sign → value f n ≤ 0 := fun c => by unfold value; rw [if_neg c]; omega
  rw [truncate_value, truncate_value]
  generalize value f m = a at *
  generalize value f n = b at *
  generalize 2 ^ f.unit = p
  split <;> split
  · exact Int.ofNat_le.2 (Nat.div_le_div_right (by omega))
  · next c d =>
    have := vm c; have := wn d
    rw [show a.toNat = 0 by omega, show (-b).toNat = 0 by omega, Nat.zero_div]; decide
  · exact Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
  · exact Int.neg_le_neg (Int.ofNat_le.2 (Nat.div_le_div_right (by omega)))

/-- Rounding treats both signs alike. -/
theorem add_flip (g : f.Good) {m n : Nat} (hm : m < 2 * f.sign) (hn : n < 2 * f.sign)
    (h : add f m n % f.sign ≤ f.inf) :
    add f (flip f m) (flip f n) % f.sign ≤ f.inf ∧ rk f (add f (flip f m) (flip f n)) = -rk f (add f m n) := by
  obtain ⟨lm, em, rm, vm⟩ := flip_facts hm
  obtain ⟨ln, en, rn, vn⟩ := flip_facts hn
  have i := (not_congr (add_nan g m n)).1 (by omega)
  have k : ¬f.inf < add f (flip f m) (flip f n) % f.sign := by
    refine (not_congr (add_nan g ..)).2 ?_
    rw [em, en]
    rintro (a | a | ⟨a, b, c⟩)
    · omega
    · omega
    · refine i (.inr (.inr ⟨a, b, fun d => c (d ▸ rfl)⟩))
  have k : add f (flip f m) (flip f n) % f.sign ≤ f.inf := by omega
  refine ⟨k, ?_⟩
  have p := g.inf_pos
  have c := add_cases g hm hn h
  have c' := add_cases g lm ln k
  have bm := rk_bounds hm (by omega)
  have bn := rk_bounds hn (by omega)
  rw [rm, rn, em, en, vm, vn] at c'
  rcases c with ⟨c1, c2, c3⟩ | c <;> rcases c' with ⟨c1', c2', c3'⟩ | c'
  · rw [c3, c3', show -value f m + -value f n = -(value f m + value f n) by omega]
    rcases rnd_neg (f := f) (v := value f m + value f n) with e | e
    · exact e
    · rw [e]; unfold rnd; rw [Int.neg_zero, if_pos (by decide)]
      have := round_zero g
      have e : ((round f (Int.toNat 0) 1 : Nat) : Int) = 0 := congrArg Int.ofNat this
      omega
  all_goals
    clear i h k
    generalize rk f (add f m n) = x at *
    generalize rk f (add f (flip f m) (flip f n)) = x' at *
    omega

theorem add_opposite (g : f.Good) {m n m' n' : Nat} (hm : m < 2 * f.sign) (hn : n < 2 * f.sign)
    (hm' : m' < 2 * f.sign) (hn' : n' < 2 * f.sign)
    (h : add f m n % f.sign ≤ f.inf) (h' : add f m' n' % f.sign ≤ f.inf)
    (a : rk f m + rk f m' = 0) (b : rk f n + rk f n' = 0) : rk f (add f m n) + rk f (add f m' n') = 0 := by
  obtain ⟨k, e⟩ := add_flip g hm hn h
  obtain ⟨lm, _, rm, _⟩ := flip_facts hm
  obtain ⟨ln, _, rn, _⟩ := flip_facts hn
  have := add_mono g lm ln hm' hn' k h' (by omega) (by omega)
  have := add_mono g hm' hn' lm ln h' k (by omega) (by omega)
  omega
/-! ### Whole numbers -/

theorem multiple_le (d n : Nat) : multiple d n ≤ n := Nat.sub_le ..
theorem le_multiple {d a n : Nat} (h : a ≤ n) (m : d ∣ a) : a ≤ multiple d n := by
  obtain ⟨k, rfl⟩ := m
  by_cases z : d = 0
  · subst z; simp
  · have q : k ≤ n / d := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm]; exact h)
    have := Nat.mul_le_mul_left d q
    have := Nat.div_add_mod n d
    unfold multiple; omega
theorem multiple_dvd (d n : Nat) : d ∣ multiple d n := Nat.dvd_sub_mod n
theorem multiple_mono (d : Nat) {m n : Nat} (h : m ≤ n) : multiple d m ≤ multiple d n :=
  le_multiple (Nat.le_trans (multiple_le ..) h) (multiple_dvd ..)

/-- What the proofs need to know about a format with whole numbers. -/
structure Format.Whole (f : Format) : Prop where
  digits : f.digits ≤ f.unit
  top : (f.unit + 2) * f.hidden ≤ f.inf

/-- What the three ways to a whole number have in common. -/
structure Rounder (f : Format) (r : Format → Nat → Nat) : Prop where
  mono : ∀ {m n : Nat}, m ≤ n → r f m ≤ r f n
  zero : r f 0 = 0
  one : ∀ {n : Nat}, one f ≤ n → one f ≤ r f n
  large : ∀ {n : Nat}, (f.unit + 1) * f.hidden ≤ n → r f n = n

theorem hidden_pos (g : f.Good) : 0 < f.hidden := by rw [g.hidden]; exact Nat.two_pow_pos _

theorem step_dvd (g : f.Good) (w : f.Whole) {n : Nat} (h : one f ≤ n) (k : Nat) : step f n ∣ k * f.hidden := by
  have q : f.unit + 1 - f.digits ≤ n / f.hidden := (Nat.le_div_iff_mul_le (hidden_pos g)).2 h
  have := w.digits
  refine Nat.dvd_trans ?_ (Nat.dvd_mul_left ..)
  unfold step; rw [g.hidden] at *; exact Nat.pow_dvd_pow 2 (by omega)

/-- From 1 on, each of them drops the end of n, after adding less than a step. -/
theorem steps (g : f.Good) (w : f.Whole) (r : Format → Nat → Nat) (c : Nat → Nat) (hc : ∀ s, 0 < s → c s < s)
    (small : ∀ {m n : Nat}, m ≤ n → n < one f → r f m ≤ r f n) (below : ∀ {n : Nat}, n < one f → r f n ≤ one f) (zero : r f 0 = 0)
    (big : ∀ {n : Nat}, one f ≤ n → r f n = multiple (step f n) (n + c (step f n))) : Rounder f r := by
  have hp := hidden_pos g
  have low {n : Nat} (h : one f ≤ n) : n / f.hidden * f.hidden ≤ r f n := by
    rw [big h]
    exact le_multiple (Nat.le_trans (Nat.div_mul_le_self ..) (Nat.le_add_right ..)) (step_dvd g w h _)
  have least {n : Nat} (h : one f ≤ n) : one f ≤ r f n := by
    refine Nat.le_trans ?_ (low h)
    exact Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le hp).2 h)
  have high {n : Nat} (h : one f ≤ n) : r f n ≤ (n / f.hidden + 1) * f.hidden := by
    rw [big h]
    have pos : 0 < step f n := Nat.two_pow_pos _
    have less := Nat.lt_mul_of_div_lt (Nat.lt_succ_self (n / f.hidden)) hp
    obtain ⟨a, ha⟩ := step_dvd g w h (n / f.hidden + 1)
    obtain ⟨b, hb⟩ := multiple_dvd (step f n) (n + c (step f n))
    have k := multiple_le (step f n) (n + c (step f n))
    have := hc _ pos
    rw [Nat.succ_eq_add_one] at less
    rw [hb] at k ⊢; rw [ha] at less ⊢
    refine Nat.mul_le_mul_left _ ?_
    have : step f n * b < step f n * (a + 1) := by rw [Nat.mul_add]; omega
    have := Nat.lt_of_mul_lt_mul_left this
    omega
  refine ⟨fun {m n} h => ?_, zero, least, fun {n} h => ?_⟩
  · by_cases a : one f ≤ n
    · by_cases b : one f ≤ m
      · by_cases e : m / f.hidden = n / f.hidden
        · rw [big a, big b, show step f m = step f n by unfold step; rw [e]]
          exact multiple_mono _ (by omega)
        · have := Nat.div_le_div_right (c := f.hidden) h
          refine Nat.le_trans (high b) (Nat.le_trans ?_ (low a))
          exact Nat.mul_le_mul_right _ (by omega)
      · exact Nat.le_trans (below (by omega)) (least a)
    · exact small h (by omega)
  · have q := (Nat.le_div_iff_mul_le hp).2 h
    have o : one f ≤ n := Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) h
    rw [big o, show step f n = 1 by unfold step; rw [show f.unit + 1 - n / f.hidden = 0 by omega]]
    have := hc 1 (by decide)
    unfold multiple; omega

theorem down_rounder (g : f.Good) (w : f.Whole) : Rounder f down := by
  refine steps g w down (fun _ => 0) (fun _ h => h) (fun h k => ?_) (fun h => ?_) ?_ (fun h => ?_) <;> unfold down
  · rw [if_pos (by omega), if_pos k]; exact Nat.le_refl _
  · rw [if_pos h]; exact Nat.zero_le _
  · split <;> simp [multiple]
  · rw [if_neg (by omega)]; rfl

theorem up_rounder (g : f.Good) (w : f.Whole) : Rounder f up := by
  have p : 0 < one f := Nat.mul_pos (by have := w.digits; omega) (hidden_pos g)
  refine steps g w up (fun s => s - 1) (fun _ h => by simp only; omega) (fun h k => ?_) (fun h => ?_) ?_ (fun h => ?_) <;> unfold up
  · repeat' split
    all_goals omega
  · repeat' split
    all_goals omega
  · rfl
  · rw [if_neg (by omega), if_neg (by omega)]

theorem half_rounder (g : f.Good) (w : f.Whole) (two : 2 * f.hidden ≤ one f) : Rounder f half := by
  have := hidden_pos g
  refine steps g w half (fun s => s / 2) (fun _ h => by simp only; omega) (fun h k => ?_) (fun h => ?_) (if_pos (by omega)) (fun h => ?_) <;> unfold half
  · repeat' split
    all_goals omega
  · repeat' split
    all_goals omega
  · rw [if_neg (by omega), if_neg (by omega)]

theorem down_le (n : Nat) : down f n ≤ n := by
  unfold down; split
  · exact Nat.zero_le _
  · exact multiple_le ..

theorem le_up (n : Nat) : n ≤ up f n := by
  unfold up
  repeat' split
  · omega
  · omega
  · have p : 0 < step f n := Nat.two_pow_pos _
    have := Nat.mod_lt (n + (step f n - 1)) p
    unfold multiple; omega

/-- What whole says about a number and its result, in terms of rank. -/
theorem whole_facts (g : f.Good) (w : f.Whole) {p q : Format → Nat → Nat} (hp : Rounder f p) (hq : Rounder f q) {n : Nat} (hn : n < 2 * f.sign) :
    (n < f.sign ∧ whole f p q n = p f n ∧ p f n < f.sign ∧ (f.inf ≤ n → p f n = n) ∧ (n < f.inf → p f n < f.inf) ∧ (one f ≤ n → one f ≤ p f n) ∧ p f 0 = 0) ∨
    (f.sign ≤ n ∧ whole f p q n = f.sign + q f (n - f.sign) ∧ q f (n - f.sign) < f.sign ∧ (f.inf ≤ n - f.sign → q f (n - f.sign) = n - f.sign) ∧
      (n - f.sign < f.inf → q f (n - f.sign) < f.inf) ∧ (one f ≤ n - f.sign → one f ≤ q f (n - f.sign)) ∧ q f 0 = 0) := by
  have pos := hidden_pos g
  have top := w.top
  have split : (f.unit + 2) * f.hidden = (f.unit + 1) * f.hidden + f.hidden := Nat.succ_mul ..
  have sg := g.sign
  have each {r : Format → Nat → Nat} (h : Rounder f r) (m : Nat) (hm : m < f.sign) :
      r f m < f.sign ∧ (f.inf ≤ m → r f m = m) ∧ (m < f.inf → r f m < f.inf) := by
    have big : f.inf ≤ m → r f m = m := fun k => h.large (by omega)
    have less : m < f.inf → r f m < f.inf := fun k => by
      by_cases c : (f.unit + 1) * f.hidden ≤ m
      · rw [h.large c]; exact k
      · have := h.mono (show m ≤ (f.unit + 1) * f.hidden by omega)
        rw [h.large (Nat.le_refl _)] at this; omega
    refine ⟨?_, big, less⟩
    by_cases c : m < f.inf
    · have := less c; omega
    · rw [big (by omega)]; exact hm
  unfold whole
  by_cases c : n < f.sign
  · left; rw [if_pos c]; have e := each hp n c
    exact ⟨c, rfl, e.1, e.2.1, e.2.2, hp.one, hp.zero⟩
  · right; rw [if_neg c, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have e := each hq (n - f.sign) (by omega)
    exact ⟨by omega, rfl, e.1, e.2.1, e.2.2, hq.one, hq.zero⟩

theorem whole_mono (g : f.Good) (w : f.Whole) {p q : Format → Nat → Nat} (hp : Rounder f p) (hq : Rounder f q) {m n : Nat}
    (hm : m < 2 * f.sign) (hn : n < 2 * f.sign) (h : rk f m ≤ rk f n) : rk f (whole f p q m) ≤ rk f (whole f p q n) := by
  unfold rk at h ⊢
  rcases whole_facts g w hp hq hm with ⟨a, e, b, _⟩ | ⟨a, e, b, _⟩ <;> rcases whole_facts g w hp hq hn with ⟨a', e', b', _⟩ | ⟨a', e', b', _⟩ <;>
    rw [e, e'] <;> simp only [a, a', b, b', if_true, Nat.not_lt.2, if_false, Nat.not_lt.2 (Nat.le_add_right ..)] at h ⊢
  · have := hp.mono (show m ≤ n by omega); omega
  · have z : m = 0 := by omega
    have z' : n - f.sign = 0 := by omega
    rw [z, z', hp.zero, hq.zero]; omega
  · omega
  · have := hq.mono (show n - f.sign ≤ m - f.sign by omega); omega
theorem down_small {n : Nat} (h : n < one f) : down f n = 0 := if_pos h

theorem up_small {n : Nat} (h : n < one f) : (n = 0 ∧ up f n = 0) ∨ (0 < n ∧ up f n = one f) := by
  unfold up
  by_cases z : n = 0
  · exact .inl ⟨z, if_pos z⟩
  · exact .inr ⟨by omega, by rw [if_neg z, if_pos h]⟩

theorem half_small {n : Nat} (h : n < one f) :
    (n < one f - f.hidden ∧ half f n = 0) ∨ (one f - f.hidden ≤ n ∧ half f n = one f) := by
  unfold half
  by_cases z : n < one f - f.hidden
  · exact .inl ⟨z, if_pos z⟩
  · exact .inr ⟨by omega, by rw [if_neg z, if_pos h]⟩
end RuleFloat.Float
