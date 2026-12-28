import RuleArithmetic

/- Proofs about products that may not fit: bits.Mul64 gives the whole product in
   two words, and code such as `c := a * b; if c/b != a` finds out whether the
   product was too large. Linear arithmetic takes each product of two variables
   as one number, so it only needs what these say about that number. -/
namespace RuleProduct
open Lean Meta Elab Tactic RuleArithmetic

/-- The code of math/bits.Mul64 in Go, for numbers. -/
def goMul64 (x y : Nat) : Nat × Nat :=
  (((((((((x : Nat) >>> 32) * ((y : Nat) >>> 32)) % 18446744073709551616) + ((((((((x : Nat) >>> 32) * (y &&& 4294967295)) % 18446744073709551616) +
    (((((x &&& 4294967295) * (y &&& 4294967295)) % 18446744073709551616) : Nat) >>> 32)) % 18446744073709551616) : Nat) >>> 32)) % 18446744073709551616) +
    (((((((((((x : Nat) >>> 32) * (y &&& 4294967295)) % 18446744073709551616) + (((((x &&& 4294967295) * (y &&& 4294967295)) % 18446744073709551616) : Nat) >>> 32)) %
    18446744073709551616) &&& 4294967295) + (((x &&& 4294967295) * ((y : Nat) >>> 32)) % 18446744073709551616)) % 18446744073709551616) : Nat) >>> 32)) %
    18446744073709551616), ((x * y) % 18446744073709551616))

theorem small_product (a b : Nat) (ha : a < 4294967296) (hb : b < 4294967296) : a * b ≤ 18446744065119617025 :=
  Nat.mul_le_mul (Nat.le_pred_of_lt ha) (Nat.le_pred_of_lt hb)

theorem halves_product (a b c d : Nat) :
    (a * 4294967296 + b) * (c * 4294967296 + d) = a * c * 18446744073709551616 + a * d * 4294967296 + b * c * 4294967296 + b * d := by
  have h1 : a * 4294967296 * (c * 4294967296) = a * c * 18446744073709551616 := Nat.mul_mul_mul_comm ..
  have h2 : a * 4294967296 * d = a * d * 4294967296 := Nat.mul_right_comm ..
  have h3 : b * (c * 4294967296) = b * c * 4294967296 := (Nat.mul_assoc ..).symm
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, h1, h2, h3]
  omega

theorem mul64 (x y : Nat) (hx : x < 18446744073709551616) (hy : y < 18446744073709551616) :
    goMul64 x y = (x * y / 18446744073709551616, x * y % 18446744073709551616) := by
  have low : ∀ n : Nat, n &&& 4294967295 = n % 4294967296 := fun n => Nat.and_two_pow_sub_one_eq_mod n 32
  have high : ∀ n : Nat, n >>> 32 = n / 4294967296 := fun n => Nat.shiftRight_eq_div_pow n 32
  unfold goMul64
  refine Prod.ext ?_ rfl
  simp only [low, high]
  have whole := halves_product (x / 4294967296) (x % 4294967296) (y / 4294967296) (y % 4294967296)
  rw [Nat.div_add_mod' x, Nat.div_add_mod' y] at whole
  have h1 := small_product (x / 4294967296) (y / 4294967296) (by omega) (by omega)
  have h2 := small_product (x / 4294967296) (y % 4294967296) (by omega) (by omega)
  have h3 := small_product (x % 4294967296) (y / 4294967296) (by omega) (by omega)
  have h4 := small_product (x % 4294967296) (y % 4294967296) (by omega) (by omega)
  rw [whole]
  generalize x / 4294967296 * (y / 4294967296) = p at *
  generalize x / 4294967296 * (y % 4294967296) = q at *
  generalize x % 4294967296 * (y / 4294967296) = r at *
  generalize x % 4294967296 * (y % 4294967296) = s at *
  omega

/-- The same where the code calls it, which takes the operands modulo 2^64. -/
theorem mul64_mod (x y : Nat) (hx : x < 18446744073709551616) (hy : y < 18446744073709551616) :
    goMul64 (x % 18446744073709551616) (y % 18446744073709551616) = (x * y / 18446744073709551616, x * y % 18446744073709551616) := by
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, mul64 x y hx hy]

/-- Division gives a factor back exactly if the product fits. -/
theorem fits_right (a b m : Nat) (hb : 0 < b) (hm : 0 < m) : (a * b % m / b = a) = (a * b < m) := by
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · have := Nat.div_mul_le_self (a * b % m) b
    rw [h] at this
    exact Nat.lt_of_le_of_lt this (Nat.mod_lt _ hm)
  · rw [Nat.mod_eq_of_lt h, Nat.mul_div_cancel a hb]
theorem fits_left (a b m : Nat) (ha : 0 < a) (hm : 0 < m) : (a * b % m / a = b) = (a * b < m) := by
  rw [Nat.mul_comm a b]; exact fits_right b a m ha hm

/-- What linear arithmetic needs about a product if a factor is 0 or 1. -/
theorem product_size (a b : Nat) : (a = 0 → a * b = 0) ∧ (b = 0 → a * b = 0) ∧ (a = 1 → a * b = b) ∧ (b = 1 → a * b = a) ∧
    (0 < b → a ≤ a * b) ∧ (0 < a → b ≤ a * b) :=
  ⟨fun h => by rw [h, Nat.zero_mul], fun h => by rw [h, Nat.mul_zero], fun h => by rw [h, Nat.one_mul], fun h => by rw [h, Nat.mul_one],
    Nat.le_mul_of_pos_right a, fun h => Nat.le_mul_of_pos_left b h⟩

theorem product_bound (a b : Nat) : a < 18446744073709551616 → b < 18446744073709551616 → a * b ≤ 340282366920938463426481119284349108225 :=
  fun ha hb => Nat.mul_le_mul (Nat.le_pred_of_lt ha) (Nat.le_pred_of_lt hb)

/-- Add what is known about each product of two variables. -/
elab "product_facts" : tactic => do
  let mut seen : Array Expr := #[]
  for e in ← allTerms do
    let (``HMul.hMul, #[.const ``Nat _, _, _, _, a, b]) := e.getAppFnArgs | continue
    if e.hasLooseBVars || (number? a).isSome || (number? b).isSome || seen.contains e then continue
    seen := seen.push e
    learn (return mkApp2 (mkConst ``product_size) a b)
    learn (return mkApp2 (mkConst ``small_product) a b)
    learn (return mkApp2 (mkConst ``product_bound) a b)
  if seen.isEmpty then throwError "no products"

/-- Prove a rule about products. -/
macro "products" : tactic => `(tactic| (
  (repeat' split_if) <;>
  (try simp (discharger := omega) only [Nat.mod_eq_of_lt] at *) <;>
  (try simp (discharger := omega) only [true_eq_decide_iff, false_eq_decide_iff, decide_eq_true_eq, decide_eq_false_iff_not, Decidable.not_not, fits_right, fits_left, Nat.mul_div_cancel, Nat.mul_div_cancel_left, not_true_eq_false, ne_eq] at *) <;>
  (try product_facts) <;> omega))

/-- Say in the model what the function `n` returns, if it is bits.Mul64, and
otherwise only what its code is. -/
elab "link_mul64 " n:ident : command => Command.liftCoreM do
  let impl := n.getId ++ `implementation
  let some d := (← getEnv).find? impl | throwError "no function {n}"
  let add (value : Expr) : CoreM Unit := do
    let type := mkApp3 (mkConst ``Eq [1]) d.type (mkConst impl) value
    addDecl (.thmDecl { name := n.getId ++ `written, levelParams := [], type, value := mkApp2 (mkConst ``Eq.refl [1]) d.type (mkConst impl) })
  try add (mkConst ``goMul64) catch _ => add d.value!

end RuleProduct
