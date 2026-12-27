import RuleFloat64
import RuleRune
import RuleSplit

/- The rounding in time.ParseDuration. The function adds the digits after the point
   to a whole number x and multiplies a scale by ten for each. At the end it
   converts x * (unit / scale) to a whole number, and the model panics if an
   integer cannot hold it. This is proved here once: the result is at most 2^60. -/

namespace RuleDuration
open RuleFloat.Float

/-- The number 1 as a multiple of the smallest number. -/
def P : Nat := 2 ^ format64.unit
theorem unitP : 2 ^ format64.unit = P := rfl
theorem P_pos : 0 < P := by decide +kernel
/-- The bits of 2^k. -/
def pow (k : Nat) : Nat := (1023 + k) * 4503599627370496

theorem pow0 : pow 0 = 4607182418800017408 := rfl
theorem pow42 : pow 42 = 4796333603149578240 := rfl
theorem pow50 : pow 50 = 4832362400168542208 := rfl
theorem pow60 : pow 60 = 4877398396442247168 := rfl
theorem pow63 : pow 63 = 4890909195324358656 := rfl
attribute [irreducible] P
theorem du : format64.digits ≤ format64.unit := by decide
theorem big : (format64.unit + 2) * format64.hidden ≤ format64.inf := by decide +kernel
unseal P in
theorem size_pow : ∀ k : Fin 64, size format64 (pow k) = 2 ^ k.val * P := by decide +kernel
theorem size_two {k : Nat} (h : k < 64) : size format64 (pow k) = 2 ^ k * P := size_pow ⟨k, h⟩
unseal P in
theorem size_ten : size format64 4621819117588971520 = 10 * P := by decide +kernel
unseal P in
theorem size_one : size format64 (pow 0) = P := by decide +kernel
theorem infE : format64.inf = 9218868437227405312 := rfl
theorem signE : format64.sign = 9223372036854775808 := rfl

/-- What holds for the fraction x and its scale s, the bits of a number. As long
as the scale is small enough to be exact, x is smaller. After that the scale is
at least 2^50. -/
def Below (x s : Nat) : Prop :=
  x ≤ 9223372036854775808 ∧ s ≤ format64.inf ∧ pow 0 ≤ s ∧ ((s < format64.inf ∧ (x + 1) * P ≤ size format64 s) ∨ pow 50 ≤ s)

theorem below_start : Below 0 4607182418800017408 := by
  refine ⟨by decide, by decide, by decide, .inl ⟨by decide, ?_⟩⟩
  have := size_one
  rw [show pow 0 = 4607182418800017408 from rfl] at this
  omega

theorem below_next {x s c : Nat} (h : Below x s) (hc : c ≤ 9) (fits : 10 * x + c ≤ 9223372036854775808) :
    Below (10 * x + c) (mulSize format64 s 4621819117588971520) := by
  obtain ⟨_, le, one, h⟩ := h
  have g := RuleFloat.Float.good64
  have nn := mulSize_nan g s 4621819117588971520
  have i := infE
  have := pow0; have := pow42; have := pow50; have := pow60; have := pow63
  have fin : mulSize format64 s 4621819117588971520 ≤ format64.inf := by omega
  have up : s ≤ mulSize format64 s 4621819117588971520 := by
    have e := mulSize_one g (o := pow 0) (x := s) (by decide) (by decide) (size_one.trans unitP.symm) le
    have := mulSize_mono g (Nat.le_refl s) (show pow 0 ≤ 4621819117588971520 by decide) (by omega) fin
    omega
  refine ⟨fits, fin, by omega, ?_⟩
  rcases h with ⟨lt, h⟩ | h
  · by_cases top : mulSize format64 s 4621819117588971520 = format64.inf
    · right; rw [top]; decide
    have e : mulSize format64 s 4621819117588971520 = round format64 (size format64 s * size format64 4621819117588971520) P := by
      unfold mulSize
      rw [if_neg (by omega), if_neg (by omega), unitP]
    have pos : 0 < P := P_pos
    have key {v : Nat} (hv : v ≤ 10 * (x + 1)) : v * P * P ≤ size format64 s * size format64 4621819117588971520 := by
      rw [size_ten, ← Nat.mul_assoc]
      refine Nat.mul_le_mul_right _ ?_
      calc v * P ≤ 10 * (x + 1) * P := Nat.mul_le_mul_right _ hv
        _ = 10 * ((x + 1) * P) := Nat.mul_assoc ..
        _ ≤ 10 * size format64 s := Nat.mul_le_mul_left _ h
        _ = _ := Nat.mul_comm ..
    by_cases small : 10 * x + c + 1 < 9007199254740992
    · left
      obtain ⟨m, hm, em⟩ := size_exact g du big (v := 10 * x + c + 1) (by omega) small
      rw [unitP] at em
      have := le_round g (a := size format64 s * size format64 4621819117588971520) hm pos (by rw [em]; exact key (by omega))
      rw [← e] at this
      refine ⟨by omega, ?_⟩
      rw [← em]
      exact size_le g this (by omega)
    · right
      rw [e]
      refine le_round g (by decide) pos ?_
      rw [size_two (by decide)]
      exact key (by omega)
  · right; omega

/-- A whole number up to 2^k is at most 2^k after rounding. -/
theorem ofInt_le {v k : Nat} (hk : k < 64) (h : v ≤ 2 ^ k) : ofInt format64 (v : Int) ≤ pow k := by
  unfold ofInt
  rw [if_pos (Int.natCast_nonneg _), Int.toNat_natCast, unitP]
  refine round_le RuleFloat.Float.good64 ?_ (by decide) ?_
  · rw [infE]; unfold pow; omega
  · rw [show size format64 (pow k) = 2 ^ k * P from size_pow ⟨k, hk⟩, Nat.mul_one, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ h

theorem table : ∀ k : Fin 50, mulSize format64 (pow (k + 1)) (divSize format64 (pow 42) (pow k)) ≤ pow 60 := by decide +kernel
theorem last : mulSize format64 (pow 63) (divSize format64 (pow 42) (pow 50)) ≤ pow 60 := by decide +kernel

/-- The conversion in ParseDuration keeps the number: it is at most 2^60. -/
theorem converts {x s u : Nat} (h : Below x s) (hu : u ≤ 4398046511104) :
    Fits format64 0 18446744073709551615 (mul format64 (ofInt format64 (x : Int)) (div format64 (ofInt format64 (u : Int)) s)) := by
  obtain ⟨hx, le, one, h⟩ := h
  have g := RuleFloat.Float.good64
  have i := infE
  have := pow0; have := pow42; have := pow50; have := pow60; have := pow63
  have sg := signE
  have b42 : pow 42 < format64.inf := by decide
  have b63 : pow 63 < format64.inf := by decide
  have b60 : pow 60 < format64.inf := by decide
  have p0 : 0 < pow 0 := by decide
  have ub := ofInt_le (k := 42) (by decide) hu
  have xb := ofInt_le (k := 63) (by decide) hx
  have least : ∃ a b, ofInt format64 (x : Int) ≤ a ∧ a < format64.inf ∧ b ≤ s ∧ 0 < b ∧ mulSize format64 a (divSize format64 (pow 42) b) ≤ pow 60 := by
    by_cases high : pow 50 ≤ s
    · exact ⟨pow 63, pow 50, xb, b63, high, by decide, last⟩
    · rcases h with ⟨lt, h⟩ | h
      · obtain ⟨k, hk⟩ : ∃ k, k = s / 4503599627370496 - 1023 := ⟨_, rfl⟩
        have k50 : k < 50 := by unfold pow at *; omega
        have lo : pow k ≤ s := by unfold pow at *; omega
        have hi : s < pow (k + 1) := by unfold pow at *; omega
        have sz : size format64 s < 2 ^ (k + 1) * P := by
          rw [← size_pow ⟨k + 1, by omega⟩]
          exact size_lt g lt hi (by rw [i]; unfold pow; omega)
        have : x + 1 < 2 ^ (k + 1) := by
          have := Nat.lt_of_le_of_lt h sz
          exact Nat.lt_of_mul_lt_mul_right this
        exact ⟨pow (k + 1), pow k, ofInt_le (by omega) (by omega), by rw [i]; unfold pow; omega, lo,
          by unfold pow; omega, table ⟨k, k50⟩⟩
      · exact absurd h high
  obtain ⟨a, b, ha, ainf, hb, b0, bound⟩ := least
  generalize ofInt format64 (x : Int) = X at *
  generalize ofInt format64 (u : Int) = U at *
  obtain ⟨de, dl, ds⟩ := div_signed g U s
  rw [Nat.mod_eq_of_lt (show U < format64.sign by omega), Nat.mod_eq_of_lt (show s < format64.sign by omega)] at de ds
  have dn := divSize_nan g U s
  have dn' := divSize_nan g (pow 42) b
  have q := divSize_mono g (show U ≤ pow 42 by omega) hb (by omega) (by omega)
  have dlt := (ds (by omega)).2 (by omega)
  rw [Nat.mod_eq_of_lt dlt] at de
  obtain ⟨me, ml, ms⟩ := mul_signed g X (div format64 U s)
  rw [Nat.mod_eq_of_lt (show X < format64.sign by omega), Nat.mod_eq_of_lt dlt, de] at me ms
  have qi : divSize format64 U s ≠ format64.inf := by
    intro e
    have : mulSize format64 a (divSize format64 (pow 42) b) ≤ format64.inf := by omega
    have nn := mulSize_nan g a (divSize format64 (pow 42) b)
    have t : divSize format64 (pow 42) b = format64.inf := by omega
    unfold mulSize at bound
    rw [if_neg (by omega), if_pos (.inr t)] at bound
    split at bound <;> have := g.nan <;> omega
  have mn := mulSize_nan g X (divSize format64 U s)
  have r := mulSize_mono g ha q (by omega) (by omega)
  have mlt := (ms (by omega)).2 (by omega)
  rw [Nat.mod_eq_of_lt mlt] at me
  rw [de]
  refine ⟨by rw [Nat.mod_eq_of_lt mlt]; omega, ?_⟩
  unfold truncate
  rw [if_pos mlt, unitP]
  have : size format64 (mul format64 X (divSize format64 U s)) / P ≤ 2 ^ 60 := by
    have := size_le g (show mul format64 X (divSize format64 U s) ≤ pow 60 by omega) b60
    rw [size_two (by decide)] at this
    exact Nat.div_le_of_le_mul (Nat.mul_comm P _ ▸ this)
  constructor
  · exact Int.natCast_nonneg _
  · exact Int.ofNat_le.2 (Nat.le_trans this (by decide))

/-- What is known about a result of time.ParseDuration. -/
def Known (time : Int) (failed : Bool) : Prop :=
  (failed = true → time = 0) ∧ -9223372036854775808 ≤ time ∧ time ≤ 9223372036854775807
theorem known_error : Known 0 true := ⟨fun _ => rfl, by decide, by decide⟩
theorem known_zero : Known 0 false := ⟨fun _ => rfl, by decide, by decide⟩
theorem known_time (v : BitVec 64) : Known v.toInt false :=
  ⟨fun h => absurd h (by decide), by have := BitVec.le_toInt v; omega, by have := BitVec.toInt_lt (x := v); omega⟩

/-- A result of time.ParseDuration. -/
structure Result where
  time : Int
  failed : Bool
  known : Known time failed
@[irreducible] def duration (r : Result) : Int := r.time
@[irreducible] def failed (r : Result) : Bool := r.failed
theorem duration_mk (d : Int) (e : Bool) (h : Known d e) : duration ⟨d, e, h⟩ = d := by unfold duration; rfl
theorem failed_mk (d : Int) (e : Bool) (h : Known d e) : failed ⟨d, e, h⟩ = e := by unfold failed; rfl
/-- An error comes with the duration 0. -/
theorem duration_known (r : Result) :
    (failed r = true → duration r = 0) ∧ -9223372036854775808 ≤ duration r ∧ duration r ≤ 9223372036854775807 := by
  unfold duration failed; exact r.known

open Lean Meta Elab Tactic in
/-- Prove a rule that parses constants: calculate its result in the kernel, which
is quick with large numbers. The search for a proof knows nothing about constants. -/
elab "constant_rule" : tactic => do
  let g ← popMainGoal
  g.withContext do
    let T ← instantiateMVars (← g.getType)
    let (``Exists, #[_, .lam _ _ eq _]) := T.getAppFnArgs | throwError "no loop"
    let fuel := mkNatLit 1000
    let some (α, run, goal) := (eq.instantiate1 fuel).eq? | throwError "no loop"
    unless goal.isApp do throwError "no result"
    let calculate (e : Expr) : MetaM Expr := do ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)
    let last ← calculate run
    unless last.isApp && last.appFn! == goal.appFn! do throwError "the input matters"
    unless (← calculate last.appArg!) == goal.appArg! do throwError "the input matters"
    g.assign (← mkAppOptM ``Exists.intro #[none, T.appArg!, fuel, mkApp2 (mkConst ``Eq.refl [1]) α goal])

end RuleDuration
