import RuleBits

/- Proofs about words whose masks and shifts have a width that is not a
   constant, as code for bit sets and bit fields has them. Two views are enough
   for ordinary code: a word as a number, where a shift is a division and a mask
   is a remainder, and a word as its bits, where bit i of a mask says how i
   compares with the width. In both, linear arithmetic settles what is left. -/
namespace RuleWords
open Lean Meta Elab Tactic

/-! ### Words as numbers -/

theorem toInt_small (x : BitVec w) (h : 2 * x.toNat < 2 ^ w) : x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond, if_pos h]

theorem one_run (x m : Nat) : 2 ^ 0 * (x / 2 ^ 0 % m) = x % m := by simp

theorem and_run (x c a b : Nat) (h : c = 2 ^ a * (2 ^ b - 1)) : x &&& c = 2 ^ a * (x / 2 ^ a % 2 ^ b) := by
  subst h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : a ≤ i
  · rw [Nat.sub_add_cancel h]; cases x.testBit i <;> simp [h]
  · simp [h]

/-- How `c` is `2 ^ a * (2 ^ b - 1)`, if it is. -/
def run? (c : Nat) : MetaM (Option (Nat × Nat × Expr)) := do
  if c == 0 then return none
  let mut a := 0
  while !c.testBit a do a := a + 1
  let b := (c >>> a + 1).log2
  unless c == 2 ^ a * (2 ^ b - 1) do return none
  let power (k : Nat) := mkAppM ``HPow.hPow #[mkNatLit 2, toExpr k]
  let h ← mkDecideProof (← mkEq (toExpr c) (← mkAppM ``HMul.hMul #[← power a, ← mkAppM ``HSub.hSub #[← power b, mkNatLit 1]]))
  return some (a, b, h)

/-- A mask whose set bits follow each other, as a remainder. -/
simproc_decl low_and ((_ : Nat) &&& _) := fun e => do
  let (``HAnd.hAnd, #[_, _, _, _, x, y]) := e.getAppFnArgs | return .continue
  let low? (x y : Expr) (flip : Bool) : SimpM (Option Simp.Step) := do
    let some n ← Nat.fromExpr? y | return none
    let some (a, b, h) ← run? n | return none
    let p ← mkAppM ``and_run #[x, y, toExpr a, toExpr b, h]
    let p ← if flip then mkEqTrans (← mkAppM ``Nat.and_comm #[y, x]) p else pure p
    let bits (x : Expr) := mkAppM ``HMod.hMod #[x, toExpr (2 ^ b)]
    if a == 0 then
      let r ← bits x
      return some (.done { expr := r, proof? := some (← mkEqTrans p (← mkAppM ``one_run #[x, toExpr (2 ^ b)])) })
    let r ← mkAppM ``HMul.hMul #[toExpr (2 ^ a), ← bits (← mkAppM ``HDiv.hDiv #[x, toExpr (2 ^ a)])]
    return some (.done { expr := r, proof? := some (← mkExpectedTypeHint p (← mkEq e r)) })
  if let some s ← low? x y false then return s
  if let some s ← low? y x true then return s
  return .continue

/-- Write a statement about words as one about numbers. -/
syntax "word_numbers" (Lean.Parser.Tactic.location)? : tactic
macro_rules | `(tactic| word_numbers $[$l]?) => `(tactic| simp only [BitVec.le_def, BitVec.lt_def, BitVec.toNat_eq, BitVec.toNat_and, BitVec.toNat_or,
  BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_umod, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofInt,
  BitVec.ofNat_eq_ofNat, BitVec.toNat_setWidth, List.length_set, List.length_replicate, Nat.and_zero, Nat.zero_and, low_and, Nat.shiftRight_eq_div_pow, gt_iff_lt, ge_iff_le, ne_eq, Classical.not_not, Nat.reducePow, Nat.reduceMod,
  Int.reducePow, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide] $[$l]?)

/-- Prove a side condition. A failure is not an error of the proof. -/
elab "word_bound" : tactic => withoutRecover do evalTactic (← `(tactic| ((try word_numbers at *) <;> omega)))

theorem ofNat_small (n w : Nat) (h : n < 2 ^ w) : (BitVec.ofNat w n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem sub_small (m n w : Nat) (h : m < 2 ^ w) (k : n ≤ m) : (BitVec.ofNat w m - BitVec.ofNat w n).toNat = m - n := by
  have := ofNat_small n w (by omega)
  have := ofNat_small m w h
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
  omega

theorem signed_word (x : BitVec 64) : (x.toInt % 18446744073709551616).toNat = x.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]; have := x.isLt; split <;> omega

/-- Drop the remainders that say that numbers wrap around, where they do not. -/
syntax "word_exact" (Lean.Parser.Tactic.location)? : tactic
macro_rules | `(tactic| word_exact $[$l]?) => `(tactic| simp (disch := word_bound) only [ofNat_small, sub_small, signed_word, Nat.min_eq_left] $[$l]?)

/-- An index is a word that is used as a signed number. Say where it is not negative. -/
syntax "word_indexes" (Lean.Parser.Tactic.location)? : tactic
macro_rules | `(tactic| word_indexes $[$l]?) => `(tactic| simp (disch := word_bound) only [BitVec.ofNat_toNat, BitVec.setWidth_eq, toInt_small,
  Int.toNat_natCast, Int.natCast_nonneg, Int.ofNat_lt, Int.ofNat_le, true_and, and_true, List.length_set, List.length_replicate, RuleBits.new_list, Int.reduceToNat] $[$l]?)

theorem low_part (x : Nat) (n w : Nat) (h : x < 2 ^ w) : x &&& (1#w <<< n - 1#w).toNat = x % 2 ^ n := by
  by_cases hw : w = 0
  · subst hw
    rw [show x = 0 by simpa using h]; simp
  have one : (1#w).toNat = 1 := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow hw)
  have pos := Nat.two_pow_pos w
  have big := Nat.one_lt_two_pow hw
  rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, one, Nat.one_shiftLeft]
  by_cases k : n < w
  · have small := Nat.pow_lt_pow_right (show 1 < 2 by decide) k
    have := Nat.two_pow_pos n
    rw [Nat.mod_eq_of_lt small, show 2 ^ w - 1 + 2 ^ n = (2 ^ n - 1) + 2 ^ w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
      Nat.and_two_pow_sub_one_eq_mod]
  · have le := Nat.pow_le_pow_right (show 0 < 2 by decide) (show w ≤ n by omega)
    rw [Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show w ≤ n by omega)), Nat.add_zero, Nat.mod_eq_of_lt (by omega),
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]

theorem low_part' (x : BitVec w) (n : Nat) : (x &&& (1#w <<< n - 1#w)).toNat = x.toNat % 2 ^ n := by
  rw [BitVec.toNat_and, low_part _ _ _ x.isLt]

theorem high_part (x : BitVec w) (n : Nat) : (x &&& ~~~(1#w <<< n - 1#w)).toNat = x.toNat - x.toNat % 2 ^ n := by
  rw [← low_part' x n]
  generalize 1#w <<< n - 1#w = m
  have sum : (x &&& ~~~m) + (x &&& m) = x := by
    rw [BitVec.add_eq_or_of_and_eq_zero]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
      cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
  have le : (x &&& m).toNat ≤ x.toNat := by rw [BitVec.toNat_and]; exact Nat.and_le_left
  have := (BitVec.toNat_sub_of_le (BitVec.le_def.mpr le)).symm
  rw [this]
  congr 1
  exact (BitVec.eq_sub_iff_add_eq.mpr sum)

theorem one_shift (n : Nat) (h : n < w) : (1#w <<< n).toNat = 2 ^ n := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega)), Nat.one_shiftLeft]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)

/-- Read masks of a variable width as remainders of a power of two. -/
syntax "word_parts" (Lean.Parser.Tactic.location)? : tactic
macro_rules | `(tactic| word_parts $[$l]?) => `(tactic| simp (disch := word_bound) only [BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.min_eq_left, BitVec.ofNat_eq_ofNat,
  low_part, low_part', high_part, one_shift, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
  BitVec.le_def, BitVec.lt_def, BitVec.toNat_eq, gt_iff_lt, ge_iff_le] $[$l]?)

/-- Say how large the powers of two are. -/
elab "word_powers" : tactic => do
  for e in ← RuleArithmetic.allTerms do
    let (``HPow.hPow, #[.const ``Nat _, .const ``Nat _, _, _, b, n]) := e.getAppFnArgs | continue
    if e.hasLooseBVars || (RuleArithmetic.number? n).isSome || RuleArithmetic.number? b != some 2 then continue
    withMainContext do
      RuleArithmetic.learn (mkAppM ``Nat.two_pow_pos #[n])
      for k in [7, 8, 15, 16, 31, 32, 63, 64] do
        if let some h ← RuleArithmetic.linear? (← mkAppM ``LE.le #[n, toExpr k]) then
          let h ← mkAppM ``Nat.pow_le_pow_right #[← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit 2]), h]
          RuleArithmetic.learn (mkExpectedTypeHint h (← mkAppM ``LE.le #[e, toExpr (2 ^ k)]))
          return

/-! ### Words as bits -/

theorem low_mask (n i : Nat) : ((1 : BitVec w) <<< n - 1).getLsbD i = decide (i < n ∧ i < w) := by
  rw [← BitVec.testBit_toNat, BitVec.toNat_sub]
  by_cases hw : w = 0
  · subst hw; simp
  have one : (1 : BitVec w).toNat = 1 := by
    simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow hw)
  have pos := Nat.two_pow_pos w
  have big := Nat.one_lt_two_pow hw
  rw [BitVec.toNat_shiftLeft, one, Nat.one_shiftLeft]
  by_cases h : n < w
  · have small := Nat.pow_lt_pow_right (show 1 < 2 by decide) h
    have := Nat.two_pow_pos n
    rw [Nat.mod_eq_of_lt small, show 2 ^ w - 1 + 2 ^ n = (2 ^ n - 1) + 2 ^ w by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), Nat.testBit_two_pow_sub_one]
    exact decide_eq_decide.mpr ⟨fun k => ⟨k, by omega⟩, fun k => k.1⟩
  · have zero : 2 ^ n % 2 ^ w = 0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega))
    rw [zero, Nat.add_zero, Nat.mod_eq_of_lt (by omega), Nat.testBit_two_pow_sub_one]
    exact decide_eq_decide.mpr ⟨fun k => ⟨by omega, k⟩, fun k => k.2⟩

theorem low_mask' (n i : Nat) : ((1#w) <<< n - 1#w).getLsbD i = decide (i < n ∧ i < w) := low_mask n i

/-- The bits of a constant whose set bits follow each other. -/
theorem run_bits (c a b i : Nat) (h : c = 2 ^ a * (2 ^ b - 1)) : (BitVec.ofNat w c).getLsbD i = decide (a ≤ i ∧ i < a + b ∧ i < w) := by
  subst h
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
  by_cases h1 : i < w <;> by_cases h2 : a ≤ i <;> simp [h1, h2] <;> omega

theorem run_bits' (c a b i : Nat) (h : c = 2 ^ a * (2 ^ b - 1)) : c.testBit i = decide (a ≤ i ∧ i < a + b) := by
  subst h
  rw [Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
  by_cases h : a ≤ i <;> simp [h]; omega

/-- A word is below a power of two when it has no bits from there on. -/
theorem below_power (x : BitVec w) (n : Nat) (h : n < w) : x < (1 : BitVec w) <<< n ↔ ∀ i, n ≤ i → i < w → x.getLsbD i = false := by
  have one : ((1 : BitVec w) <<< n).toNat = 2 ^ n := by
    rw [BitVec.toNat_shiftLeft, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega)), Nat.one_shiftLeft]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)
  rw [BitVec.lt_def, one]
  constructor
  · intro k i hi _
    rw [← BitVec.testBit_toNat]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le k (Nat.pow_le_pow_right (by decide) hi))
  · intro k
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [BitVec.testBit_toNat]
    by_cases hw : i < w
    · exact k i hi hw
    · exact BitVec.getLsbD_of_ge _ _ (by omega)

simproc_decl const_bits (BitVec.getLsbD _ _) := fun e => do
  let (``BitVec.getLsbD, #[w, x, i]) := e.getAppFnArgs | return .continue
  let some ⟨_, v⟩ ← BitVec.fromExpr? x | return .continue
  if v.toNat == 0 then
    return .done { expr := mkConst ``Bool.false, proof? := some (← mkExpectedTypeHint (← mkAppOptM ``BitVec.getLsbD_zero #[w, i]) (← mkEq e (mkConst ``Bool.false))) }
  let some (a, b, h) ← run? v.toNat | return .continue
  let p ← mkAppOptM ``run_bits #[w, toExpr v.toNat, toExpr a, toExpr b, i, h]
  let some (_, _, r) := (← inferType p).eq? | return .continue
  return .done { expr := r, proof? := some (← mkExpectedTypeHint p (← mkEq e r)) }

simproc_decl const_bits' (Nat.testBit _ _) := fun e => do
  let (``Nat.testBit, #[x, i]) := e.getAppFnArgs | return .continue
  let some c ← Nat.fromExpr? x | return .continue
  if c == 0 then return .done { expr := mkConst ``Bool.false, proof? := some (← mkAppM ``Nat.zero_testBit #[i]) }
  let some (a, b, h) ← run? c | return .continue
  let p ← mkAppM ``run_bits' #[x, toExpr a, toExpr b, i, h]
  let some (_, _, r) := (← inferType p).eq? | return .continue
  return .done { expr := r, proof? := some p }

/-- What was written at a place is there, and nothing else has changed. -/
theorem read_same (l : List α) (x d : α) (h : i < l.length) : ((l.set i x)[i]?).getD d = x := by
  rw [List.getElem?_set_self h]; rfl

theorem read_other (l : List α) (x d : α) (h : i ≠ j) : ((l.set i x)[j]?).getD d = (l[j]?).getD d := by
  rw [List.getElem?_set_ne h]

theorem read_set (l : List α) (x d : α) : ((l.set i x)[j]?).getD d = if i = j ∧ i < l.length then x else (l[j]?).getD d := by
  by_cases h : i = j
  · subst h
    by_cases k : i < l.length
    · rw [read_same l x d k, if_pos ⟨rfl, k⟩]
    · rw [if_neg (fun e => k e.2), List.set_eq_of_length_le (by omega)]
  · rw [read_other l x d h, if_neg (fun e => h e.1)]

syntax "word_reads" (Lean.Parser.Tactic.location)? : tactic
macro_rules | `(tactic| word_reads $[$l]?) => `(tactic| simp (disch := word_bound) only [read_same, read_other, RuleBits.new_list, RuleBits.shift_within] $[$l]?)

/-- Write each bit of a word in terms of the bits of the words that it is made of. -/
syntax "each_bit" (Lean.Parser.Tactic.location)? : tactic
macro_rules | `(tactic| each_bit $[$l]?) => `(tactic| simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not, low_mask, low_mask',
  BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, const_bits, RuleBits.get_one_bit, RuleBits.zero_bit, BitVec.getLsbD_setWidth,
  BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.testBit_toNat, BitVec.getLsbD_ofNat, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftLeft,
  Nat.testBit_shiftRight, const_bits', Nat.lt_min, Nat.add_sub_cancel_left, Nat.add_sub_cancel, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.not_false, Bool.not_true] $[$l]?)

theorem bit_range (i : Nat) (h : x < 18446744073709551616) : x.testBit i = true → i < 64 := by
  intro k
  by_cases hi : i < 64
  · exact hi
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 64 ≤ i by omega)))] at k
    exact absurd k Bool.false_ne_true

/-- Say what equal words say about their bits at a place. -/
elab "equal_at " i:term : tactic => withMainContext do
  let place ← elabTerm i (some (mkConst ``Nat))
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (t, a, b) := (← instantiateMVars d.type).eq? | continue
    unless t.isAppOfArity ``BitVec 1 do continue
    let bit (x : Expr) := mkAppM ``BitVec.getLsbD #[x, place]
    let same ← mkAppM ``congrArg #[← withLocalDeclD `x t fun x => do mkLambdaFVars #[x] (← bit x), d.toExpr]
    let g ← (← getMainGoal).assert (← mkFreshUserName `bit) (← mkEq (← bit a) (← bit b)) same
    replaceMainGoal [(← g.intro1P).2]

/-- A number has no bits above those that it needs. -/
elab "bit_ranges" : tactic => do
  for e in ← RuleArithmetic.allTerms do
    let (``Nat.testBit, #[x, i]) := e.getAppFnArgs | continue
    if e.hasLooseBVars then continue
    withMainContext do
      let some h ← RuleArithmetic.linear? (← mkAppM ``LT.lt #[x, toExpr (2 ^ 64 : Nat)]) | return
      RuleArithmetic.learn (mkAppM ``bit_range #[i, h])

/-- Compare two words bit by bit. -/
macro "word_bits" : tactic => `(tactic| (
  (try simp (disch := word_bound) only [below_power])
  first
  | (apply BitVec.eq_of_getLsbD_eq; intro i hi; equal_at i)
  | (apply Nat.eq_of_testBit_eq; intro i; equal_at i)
  | (intro i low high; equal_at i)
  (try each_bit at *)
  (try bit_ranges)
  (try word_numbers at *)
  first
  | done
  | contradiction
  | grind))

/-! ### The functions of math/bits -/

/-- The number of bits that `x` needs. -/
def bitLen (x : Nat) : Nat := if x = 0 then 0 else Nat.log2 x + 1

/-- The number of zeros below the lowest of the `n` bits of `x` that is set. -/
def lowZeros : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => if x % 2 = 1 then 0 else lowZeros n (x / 2) + 1

/-- The number of the lowest `n` bits of `x` that are set. -/
def countOnes : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => x % 2 + countOnes n (x / 2)

theorem bitLen_eq (h : 2 ^ n ≤ x) (k : x < 2 ^ (n + 1)) : bitLen x = n + 1 := by
  have := Nat.two_pow_pos n
  have hx : x ≠ 0 := by omega
  rw [bitLen, if_neg hx]
  have := (Nat.le_log2 hx).mpr h
  have := (Nat.log2_lt hx).mpr k
  omega

theorem bitLen_low (h : x ≠ 0) : 2 ^ (bitLen x - 1) ≤ x := by
  rw [bitLen, if_neg h]; exact Nat.log2_self_le h

theorem bitLen_high (x : Nat) : x < 2 ^ bitLen x := by
  by_cases h : x = 0
  · subst h; decide
  · rw [bitLen, if_neg h]; exact Nat.lt_log2_self

theorem bitLen_zero : bitLen x = 0 ↔ x = 0 := by
  rw [bitLen]; split <;> omega

theorem bitLen_le (h : x < 2 ^ n) : bitLen x ≤ n := by
  by_cases hx : x = 0
  · subst hx; exact Nat.zero_le _
  · rw [bitLen, if_neg hx]; exact (Nat.log2_lt hx).mpr h

theorem bitLen_shift (h : 2 ^ k ≤ x) : bitLen (x / 2 ^ k) + k = bitLen x := by
  have pos := Nat.two_pow_pos k
  have hx : x ≠ 0 := by omega
  have hd : x / 2 ^ k ≠ 0 := by have := (Nat.le_div_iff_mul_le pos).mpr (show 1 * 2 ^ k ≤ x by omega); omega
  have low := bitLen_low hd
  have high := bitLen_high (x / 2 ^ k)
  have some : bitLen (x / 2 ^ k) ≠ 0 := fun h => hd (bitLen_zero.mp h)
  generalize bitLen (x / 2 ^ k) = n at *
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have low := (Nat.le_div_iff_mul_le pos).mp low
  have high := (Nat.div_lt_iff_lt_mul pos).mp high
  rw [← Nat.pow_add] at low high
  rw [bitLen_eq (n := m + k) low (by rwa [show m + k + 1 = m + 1 + k by omega])]
  omega

theorem lowZeros_le : ∀ n x, lowZeros n x ≤ n
  | 0, _ => Nat.le_refl _
  | n+1, x => by have := lowZeros_le n (x / 2); rw [lowZeros]; split <;> omega

/-- A number is a power of two times an odd number. -/
theorem lowZeros_spec : ∀ n x, x < 2 ^ n → x ≠ 0 → lowZeros n x < n ∧ x % 2 ^ (lowZeros n x + 1) = 2 ^ lowZeros n x
  | 0, x, h, k => by simp at h; omega
  | n+1, x, h, k => by
    rw [lowZeros]
    split
    · exact ⟨by omega, by simpa⟩
    · have := lowZeros_spec n (x / 2) (by rw [Nat.pow_succ] at h; omega) (by omega)
      refine ⟨by omega, ?_⟩
      generalize lowZeros n (x / 2) = m at *
      rw [Nat.pow_succ 2 (m + 1), Nat.mul_comm _ 2, Nat.mod_mul, this.2, Nat.pow_succ]
      omega

theorem lowZeros_zero : ∀ n, lowZeros n 0 = n
  | 0 => rfl
  | n+1 => by rw [lowZeros, if_neg (by decide), Nat.zero_div, lowZeros_zero n]

theorem countOnes_le : ∀ n x, countOnes n x ≤ n
  | 0, _ => Nat.le_refl _
  | n+1, x => by have := countOnes_le n (x / 2); rw [countOnes]; omega

theorem countOnes_zero : ∀ n x, x < 2 ^ n → (countOnes n x = 0 ↔ x = 0)
  | 0, x, h => by simp at h; simp [countOnes, h]
  | n+1, x, h => by
    have := countOnes_zero n (x / 2) (by rw [Nat.pow_succ] at h; omega)
    rw [countOnes]; omega

theorem countOnes_add : ∀ m n x, countOnes (m + n) x = countOnes m (x % 2 ^ m) + countOnes n (x / 2 ^ m)
  | 0, n, x => by simp [countOnes]
  | m+1, n, x => by
    have p : 2 ^ (m + 1) = 2 * 2 ^ m := Nat.pow_succ'
    rw [show m + 1 + n = (m + n) + 1 by omega, countOnes, countOnes, countOnes_add m n (x / 2), Nat.div_div_eq_div_mul, p,
      Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.add_assoc]

/-! The code of these functions, for words that are numbers and for bit vectors.
The tables are those of the package. -/

def lenTable : List Nat := 0 :: 1 :: (List.replicate 2 2 ++ List.replicate 4 3 ++ List.replicate 8 4 ++ List.replicate 16 5 ++ List.replicate 32 6 ++
  List.replicate 64 7 ++ List.replicate 128 8)
def onesTable : List Nat := (List.range 256).map (countOnes 8)
def zerosTable64 : List Nat := [0,1,56,2,57,49,28,3,61,58,42,50,38,29,17,4,62,47,59,36,45,43,51,22,53,39,33,30,24,18,12,5,
  63,55,48,27,60,41,37,16,46,35,44,21,52,32,23,11,54,26,40,15,34,20,31,10,25,14,19,9,13,8,7,6] ++ List.replicate 192 0
def zerosTable32 : List Nat := [0,1,28,2,29,14,24,3,30,22,20,15,25,17,4,8,31,27,13,23,21,19,16,7,26,12,18,6,11,5,10,9] ++ List.replicate 224 0

def natLen32 (x : Nat) : Int :=
  let len (x : Nat) : Int := Int.ofNat ((lenTable[x % 256]?).getD 0)
  if x ≥ 65536 then (if x >>> 16 ≥ 256 then 16 + 8 + len (x >>> 16 >>> 8) else 16 + len (x >>> 16))
  else if x ≥ 256 then 0 + 8 + len (x >>> 8) else 0 + len x

def natLen64 (x : Nat) : Int :=
  let len (x : Nat) : Int := Int.ofNat ((lenTable[x % 256]?).getD 0)
  if x ≥ 4294967296 then
    if x >>> 32 ≥ 65536 then (if x >>> 32 >>> 16 ≥ 256 then 32 + 16 + 8 + len (x >>> 32 >>> 16 >>> 8) else 32 + 16 + len (x >>> 32 >>> 16))
    else if x >>> 32 ≥ 256 then 32 + 8 + len (x >>> 32 >>> 8) else 32 + len (x >>> 32)
  else if x ≥ 65536 then (if x >>> 16 ≥ 256 then 0 + 16 + 8 + len (x >>> 16 >>> 8) else 0 + 16 + len (x >>> 16))
  else if x ≥ 256 then 0 + 8 + len (x >>> 8) else 0 + len x

def natZeros32 (x : Nat) : Int :=
  if x = 0 then 32 else Int.ofNat ((zerosTable32[((x &&& (BitVec.ofNat 32 0 - BitVec.ofNat 32 x).toNat) * 125613361 % 4294967296) >>> 27 % 256]?).getD 0)

def natZeros64 (x : Nat) : Int :=
  if x = 0 then 64 else Int.ofNat ((zerosTable64[((x &&& (BitVec.ofNat 64 0 - BitVec.ofNat 64 x).toNat) * 285870213051353865 % 18446744073709551616) >>> 58 % 256]?).getD 0)

def natOnes32 (x : Nat) : Int :=
  let ones (x : Nat) := (onesTable[x % 256]?).getD 0
  Int.ofNat ((((ones (x >>> 24) + ones (x >>> 16 &&& 255)) % 256 + ones (x >>> 8 &&& 255)) % 256 + ones (x &&& 255)) % 256)

/-- The number of bits set in each byte, in that byte. -/
def byteOnes (x : BitVec 64) : BitVec 64 :=
  let a := (x >>> 1 &&& 6148914691236517205) + (x &&& 6148914691236517205)
  let b := (a >>> 2 &&& 3689348814741910323) + (a &&& 3689348814741910323)
  b >>> 4 + b &&& 1085102592571150095

def bvOnes64 (x : BitVec 64) : Int :=
  let c := byteOnes x
  let d := c + c >>> 8
  let e := d + d >>> 16
  (BitVec.ofInt 64 (BitVec.ofNat 64 (e + e >>> 32).toNat).toInt &&& BitVec.ofInt 64 127).toInt

def natOnes64 (x : Nat) : Int :=
  let m := 18446744073709551616
  let a := ((x >>> min 1 64 &&& 6148914691236517205) + (x &&& 6148914691236517205)) % m
  let b := ((a >>> min 2 64 &&& 3689348814741910323) + (a &&& 3689348814741910323)) % m
  let c := (b >>> min 4 64 + b) % m &&& 1085102592571150095
  let d := (c + c >>> min 8 64) % m
  let e := (d + d >>> min 16 64) % m
  (BitVec.ofInt 64 (BitVec.ofNat 64 ((e + e >>> min 32 64) % m)).toInt &&& BitVec.ofInt 64 127).toInt

/-! What the code returns. -/

theorem len_table (x : Nat) (h : x < 256) : (lenTable[x]?).getD 0 = bitLen x := by
  have all : ∀ x < 256, let n := (lenTable[x]?).getD 0; x = 0 ∧ n = 0 ∨ x ≠ 0 ∧ n ≠ 0 ∧ 2 ^ (n - 1) ≤ x ∧ x < 2 ^ n := by decide +kernel
  rcases all x h with ⟨rfl, k⟩ | ⟨_, k, low, high⟩
  · exact k
  · generalize (lenTable[x]?).getD 0 = n at *
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact (bitLen_eq low high).symm

theorem ones_table (x : Nat) (h : x < 256) : (onesTable[x]?).getD 0 = countOnes 8 x := by
  simp [onesTable, h]

theorem natLen32_eq (x : Nat) (h : x < 4294967296) : natLen32 x = bitLen x := by
  have a := bitLen_shift (x := x) (k := 24)
  have b := bitLen_shift (x := x) (k := 16)
  have c := bitLen_shift (x := x) (k := 8)
  simp only [natLen32, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add, len_table, Nat.mod_lt, Nat.zero_lt_succ, Nat.reduceAdd, Int.ofNat_eq_coe] at *
  (repeat' split) <;> simp only [Nat.reducePow] at * <;> rw [Nat.mod_eq_of_lt (by omega)] <;> omega

theorem natLen64_eq (x : Nat) (h : x < 18446744073709551616) : natLen64 x = bitLen x := by
  have a := fun k => bitLen_shift (x := x) (k := k)
  have a1 := a 56; have a2 := a 48; have a3 := a 40; have a4 := a 32; have a5 := a 24; have a6 := a 16; have a7 := a 8
  clear a
  simp only [natLen64, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add, len_table, Nat.mod_lt, Nat.zero_lt_succ, Nat.reduceAdd, Int.ofNat_eq_coe] at *
  (repeat' split) <;> simp only [Nat.reducePow] at * <;> rw [Nat.mod_eq_of_lt (by omega)] <;> omega

theorem and_halves (a b : Nat) : a &&& b = 2 * (a / 2 &&& b / 2) + a % 2 * (b % 2) := by
  have h := Nat.and_div_two (a := a) (b := b)
  have l := Nat.and_mod_two_pow (a := a) (b := b) (n := 1)
  have : a % 2 &&& b % 2 = a % 2 * (b % 2) := by
    rcases Nat.mod_two_eq_zero_or_one a with p | p <;> rcases Nat.mod_two_eq_zero_or_one b with q | q <;> rw [p, q] <;> rfl
  rw [Nat.pow_one] at l
  omega

theorem and_flipped : ∀ n x, x < 2 ^ n → x &&& (2 ^ n - 1 - x) = 0
  | 0, x, h => by simp at h; simp [h]
  | n+1, x, h => by
    rw [Nat.pow_succ] at *
    rw [and_halves, show (2 ^ n * 2 - 1 - x) / 2 = 2 ^ n - 1 - x / 2 by omega, and_flipped n (x / 2) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one x with p | p
    · simp [p]
    · simp [show (2 ^ n * 2 - 1 - x) % 2 = 0 by omega]

/-- The lowest bit that is set. -/
theorem and_negated : ∀ n x, x < 2 ^ n → x ≠ 0 → x &&& (2 ^ n - x) = 2 ^ lowZeros n x
  | 0, x, h, k => by simp at h; omega
  | n+1, x, h, k => by
    rw [Nat.pow_succ] at h
    rw [Nat.pow_succ, and_halves, lowZeros]
    split
    next odd => rw [show (2 ^ n * 2 - x) / 2 = 2 ^ n - 1 - x / 2 by omega, and_flipped n (x / 2) (by omega), odd, show (2 ^ n * 2 - x) % 2 = 1 by omega]
    next even => rw [show (2 ^ n * 2 - x) / 2 = 2 ^ n - x / 2 by omega, and_negated n (x / 2) (by omega) (by omega), show x % 2 = 0 by omega, Nat.pow_succ]; omega

theorem natZeros64_eq (x : Nat) (h : x < 18446744073709551616) : natZeros64 x = lowZeros 64 x := by
  rw [natZeros64]
  split
  next z => rw [z, lowZeros_zero]; rfl
  next z =>
    have low := (lowZeros_spec 64 x h z).1
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := x) h, Nat.zero_mod, Nat.add_zero,
      Nat.mod_eq_of_lt (a := 2 ^ 64 - x) (by omega), and_negated 64 x h z]
    generalize lowZeros 64 x = k at *
    have : ∀ k < 64, Int.ofNat ((zerosTable64[(2 ^ k * 285870213051353865 % 18446744073709551616) >>> 58 % 256]?).getD 0) = k := by decide +kernel
    exact this k low

theorem natZeros32_eq (x : Nat) (h : x < 4294967296) : natZeros32 x = lowZeros 32 x := by
  rw [natZeros32]
  split
  next z => rw [z, lowZeros_zero]; rfl
  next z =>
    have low := (lowZeros_spec 32 x h z).1
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := x) h, Nat.zero_mod, Nat.add_zero,
      Nat.mod_eq_of_lt (a := 2 ^ 32 - x) (by omega), and_negated 32 x h z]
    generalize lowZeros 32 x = k at *
    have : ∀ k < 32, Int.ofNat ((zerosTable32[(2 ^ k * 125613361 % 4294967296) >>> 27 % 256]?).getD 0) = k := by decide +kernel
    exact this k low

theorem natOnes32_eq (x : Nat) (h : x < 4294967296) : natOnes32 x = countOnes 32 x := by
  rw [show 32 = 8 + (8 + (8 + 8)) from rfl, countOnes_add, countOnes_add, countOnes_add]
  have low (y : Nat) : y &&& 255 = y % 256 := Nat.and_two_pow_sub_one_eq_mod y 8
  simp only [natOnes32, low, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ones_table, Nat.mod_lt, Nat.zero_lt_succ,
    Nat.reducePow, Nat.reduceMul, Int.ofNat_eq_coe, Nat.mod_mod]
  have a := countOnes_le 8 (x % 256)
  have b := countOnes_le 8 (x / 256 % 256)
  have c := countOnes_le 8 (x / 65536 % 256)
  have d := countOnes_le 8 (x / 16777216)
  rw [Nat.mod_eq_of_lt (a := x / 16777216) (by omega)]
  omega

theorem byteOnes_low (x : BitVec 64) : byteOnes x &&& 255 = byteOnes (x &&& 255) := by simp only [byteOnes]; bits
theorem byteOnes_high (x : BitVec 64) : byteOnes x >>> 8 = byteOnes (x >>> 8) := by simp only [byteOnes]; bits

theorem byteOnes_digit (x : BitVec 64) : (byteOnes x).toNat = countOnes 8 (x.toNat % 256) + 256 * (byteOnes (x >>> 8)).toNat := by
  have low := congrArg BitVec.toNat (byteOnes_low x)
  have high := congrArg BitVec.toNat (byteOnes_high x)
  have byte : ∀ n < 256, (byteOnes (BitVec.ofNat 64 n)).toNat = countOnes 8 n := by decide +kernel
  have same : x &&& 255 = BitVec.ofNat 64 (x.toNat % 256) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (255 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
    omega
  rw [same, byte _ (Nat.mod_lt _ (by decide)), BitVec.toNat_and, show (255 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at low
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at high
  omega

theorem countOnes_bytes (x : Nat) : countOnes 64 x = countOnes 8 (x % 256) + (countOnes 8 (x / 256 % 256) + (countOnes 8 (x / 65536 % 256) +
    (countOnes 8 (x / 16777216 % 256) + (countOnes 8 (x / 4294967296 % 256) + (countOnes 8 (x / 1099511627776 % 256) +
    (countOnes 8 (x / 281474976710656 % 256) + countOnes 8 (x / 72057594037927936))))))) := by
  have h : ∀ n, n = 8 + (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) → countOnes n x = _ := fun n h => by
    rw [h, countOnes_add, countOnes_add, countOnes_add, countOnes_add, countOnes_add, countOnes_add, countOnes_add]
  have h := h 64 rfl
  simpa only [Nat.reducePow, Nat.div_div_eq_div_mul, Nat.reduceMul] using h

theorem add_bytes (c n0 n1 n2 n3 n4 n5 n6 n7 : Nat) (h0 : n0 ≤ 8) (h1 : n1 ≤ 8) (h2 : n2 ≤ 8) (h3 : n3 ≤ 8) (h4 : n4 ≤ 8) (h5 : n5 ≤ 8) (h6 : n6 ≤ 8) (h7 : n7 ≤ 8)
    (h : c = n0 + 256 * (n1 + 256 * (n2 + 256 * (n3 + 256 * (n4 + 256 * (n5 + 256 * (n6 + 256 * n7))))))) :
    (c + c / 256) % 18446744073709551616 = n0 + n1 + 256 * (n1 + n2 + 256 * (n2 + n3 + 256 * (n3 + n4 + 256 * (n4 + n5 + 256 * (n5 + n6 + 256 * (n6 + n7 + 256 * n7)))))) := by
  have : c / 256 = n1 + 256 * (n2 + 256 * (n3 + 256 * (n4 + 256 * (n5 + 256 * (n6 + 256 * n7))))) := by omega
  rw [this, h]; exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)
theorem add_pairs (c n0 n1 n2 n3 n4 n5 n6 n7 : Nat) (h0 : n0 ≤ 16) (h1 : n1 ≤ 16) (h2 : n2 ≤ 16) (h3 : n3 ≤ 16) (h4 : n4 ≤ 16) (h5 : n5 ≤ 16) (h6 : n6 ≤ 16) (h7 : n7 ≤ 16)
    (h : c = n0 + 256 * (n1 + 256 * (n2 + 256 * (n3 + 256 * (n4 + 256 * (n5 + 256 * (n6 + 256 * n7))))))) :
    (c + c / 65536) % 18446744073709551616 = n0 + n2 + 256 * (n1 + n3 + 256 * (n2 + n4 + 256 * (n3 + n5 + 256 * (n4 + n6 + 256 * (n5 + n7 + 256 * (n6 + 256 * n7)))))) := by
  have : c / 65536 = n2 + 256 * (n3 + 256 * (n4 + 256 * (n5 + 256 * (n6 + 256 * n7)))) := by omega
  rw [this, h]; exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)
theorem add_halves (c n0 n1 n2 n3 n4 n5 n6 n7 : Nat) (h0 : n0 ≤ 32) (h1 : n1 ≤ 32) (h2 : n2 ≤ 32) (h3 : n3 ≤ 32) (h4 : n4 ≤ 32)
    (h : c = n0 + 256 * (n1 + 256 * (n2 + 256 * (n3 + 256 * (n4 + 256 * (n5 + 256 * (n6 + 256 * n7))))))) :
    (c + c / 4294967296) % 18446744073709551616 % 128 = n0 + n4 := by
  have : c / 4294967296 = n4 + 256 * (n5 + 256 * (n6 + 256 * n7)) := by omega
  rw [this, h]; omega
theorem bvOnes64_eq (x : BitVec 64) : bvOnes64 x = countOnes 64 x.toNat := by
  have digits (n : Nat) (h : n < 2 ^ 64) : (byteOnes (BitVec.ofNat 64 n)).toNat = countOnes 8 (n % 256) + 256 * (byteOnes (BitVec.ofNat 64 (n / 256))).toNat := by
    have := byteOnes_digit (BitVec.ofNat 64 n)
    have same : BitVec.ofNat 64 n >>> 8 = BitVec.ofNat 64 (n / 256) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]
    rwa [same, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
  have h := x.isLt
  have a := digits x.toNat h
  rw [digits (x.toNat / 256) (by omega), digits (x.toNat / 256 / 256) (by omega), digits (x.toNat / 256 / 256 / 256) (by omega),
    digits (x.toNat / 256 / 256 / 256 / 256) (by omega), digits (x.toNat / 256 / 256 / 256 / 256 / 256) (by omega),
    digits (x.toNat / 256 / 256 / 256 / 256 / 256 / 256) (by omega), digits (x.toNat / 256 / 256 / 256 / 256 / 256 / 256 / 256) (by omega),
    show x.toNat / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 = 0 by omega, show (byteOnes (BitVec.ofNat 64 0)).toNat = 0 by decide +kernel,
    BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.mod_eq_of_lt (a := x.toNat / 256 / 256 / 256 / 256 / 256 / 256 / 256) (by omega)] at a
  simp only [Nat.div_div_eq_div_mul, Nat.reduceMul, Nat.mul_zero, Nat.add_zero] at a
  rw [countOnes_bytes]
  have b0 := countOnes_le 8 (x.toNat % 256)
  have b1 := countOnes_le 8 (x.toNat / 256 % 256)
  have b2 := countOnes_le 8 (x.toNat / 65536 % 256)
  have b3 := countOnes_le 8 (x.toNat / 16777216 % 256)
  have b4 := countOnes_le 8 (x.toNat / 4294967296 % 256)
  have b5 := countOnes_le 8 (x.toNat / 1099511627776 % 256)
  have b6 := countOnes_le 8 (x.toNat / 281474976710656 % 256)
  have b7 := countOnes_le 8 (x.toNat / 72057594037927936)
  generalize countOnes 8 (x.toNat % 256) = n0 at *
  generalize countOnes 8 (x.toNat / 256 % 256) = n1 at *
  generalize countOnes 8 (x.toNat / 65536 % 256) = n2 at *
  generalize countOnes 8 (x.toNat / 16777216 % 256) = n3 at *
  generalize countOnes 8 (x.toNat / 4294967296 % 256) = n4 at *
  generalize countOnes 8 (x.toNat / 1099511627776 % 256) = n5 at *
  generalize countOnes 8 (x.toNat / 281474976710656 % 256) = n6 at *
  generalize countOnes 8 (x.toNat / 72057594037927936) = n7 at *
  simp only [bvOnes64]
  generalize byteOnes x = y at *
  clear digits h
  have b := add_bytes _ _ _ _ _ _ _ _ _ b0 b1 b2 b3 b4 b5 b6 b7 a
  have two {m n : Nat} : m ≤ 8 → n ≤ 8 → m + n ≤ 16 := Nat.add_le_add
  have four {m n : Nat} : m ≤ 16 → n ≤ 16 → m + n ≤ 32 := Nat.add_le_add
  have c := add_pairs _ _ _ _ _ _ _ _ _ (two b0 b1) (two b1 b2) (two b2 b3) (two b3 b4) (two b4 b5) (two b5 b6) (two b6 b7) (Nat.le_trans b7 (by decide)) b
  have d := add_halves _ _ _ _ _ _ _ _ _ (four (two b0 b1) (two b2 b3)) (four (two b1 b2) (two b3 b4)) (four (two b2 b3) (two b4 b5))
    (four (two b3 b4) (two b5 b6)) (four (two b4 b5) (two b6 b7)) c
  have e : (y + y >>> 8 + (y + y >>> 8) >>> 16 + (y + y >>> 8 + (y + y >>> 8) >>> 16) >>> 32).toNat % 128 = n0 + n1 + (n2 + n3) + (n4 + n5 + (n6 + n7)) := by
    simpa only [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.reducePow] using d
  clear a b c d
  generalize y + y >>> 8 + (y + y >>> 8) >>> 16 + (y + y >>> 8 + (y + y >>> 8) >>> 16) >>> 32 = v at *
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.toInt_eq_toNat_of_lt] <;>
    rw [BitVec.toNat_and, show (BitVec.ofInt 64 127).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] <;> omega

theorem natOnes64_eq (x : Nat) (h : x < 18446744073709551616) : natOnes64 x = countOnes 64 x := by
  have := bvOnes64_eq (BitVec.ofNat 64 x)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
  rw [← this]
  simp [natOnes64, bvOnes64, byteOnes, BitVec.toNat_add, BitVec.toNat_and, Nat.mod_eq_of_lt h]

/-! The same code for bit vectors. -/

def bvLen32 (x : BitVec 32) : Int :=
  let len (x : BitVec 32) : Int := (BitVec.ofNat 64 (BitVec.ofNat 8 ((lenTable[(BitVec.ofNat 8 x.toNat).toNat]?).getD 0)).toNat).toInt
  let add (x y : Int) : Int := (BitVec.ofInt 64 (x + y)).toInt
  if x ≥ 65536 then (if x >>> 16 ≥ 256 then add (add 8 16) (len (x >>> 16 >>> 8)) else add 16 (len (x >>> 16)))
  else if x ≥ 256 then add (add 8 0) (len (x >>> 8)) else add 0 (len x)

def bvLen64 (x : BitVec 64) : Int :=
  let len (x : BitVec 64) : Int := (BitVec.ofNat 64 (BitVec.ofNat 8 ((lenTable[(BitVec.ofNat 8 x.toNat).toNat]?).getD 0)).toNat).toInt
  let add (x y : Int) : Int := (BitVec.ofInt 64 (x + y)).toInt
  if x ≥ 4294967296 then
    if x >>> 32 ≥ 65536 then
      (if x >>> 32 >>> 16 ≥ 256 then add (add 8 (add 16 32)) (len (x >>> 32 >>> 16 >>> 8)) else add (add 16 32) (len (x >>> 32 >>> 16)))
    else if x >>> 32 ≥ 256 then add (add 8 32) (len (x >>> 32 >>> 8)) else add 32 (len (x >>> 32))
  else if x ≥ 65536 then (if x >>> 16 ≥ 256 then add (add 8 (add 16 0)) (len (x >>> 16 >>> 8)) else add (add 16 0) (len (x >>> 16)))
  else if x ≥ 256 then add (add 8 0) (len (x >>> 8)) else add 0 (len x)

def bvZeros32 (x : BitVec 32) : Int :=
  if x = 0 then 32 else (BitVec.ofNat 64 (BitVec.ofNat 8 ((zerosTable32[(BitVec.ofNat 8 (((x &&& (0 - x)) * 125613361) >>> 27).toNat).toNat]?).getD 0)).toNat).toInt

def bvZeros64 (x : BitVec 64) : Int :=
  if x = 0 then 64 else (BitVec.ofNat 64 (BitVec.ofNat 8 ((zerosTable64[(BitVec.ofNat 8 (((x &&& (0 - x)) * 285870213051353865) >>> 58).toNat).toNat]?).getD 0)).toNat).toInt

def bvOnes32 (x : BitVec 32) : Int :=
  let ones (x : BitVec 32) := BitVec.ofNat 8 ((onesTable[(BitVec.ofNat 8 x.toNat).toNat]?).getD 0)
  (BitVec.ofNat 64 (ones (x >>> 24) + ones (x >>> 16 &&& 255) + ones (x >>> 8 &&& 255) + ones (x &&& 255)).toNat).toInt

theorem table_byte (t : List Nat) (h : (t.all fun n => Nat.blt n 256) = true) (i : Nat) :
    (t[i]?).getD 0 < 256 ∧ (BitVec.ofNat 64 (BitVec.ofNat 8 ((t[i]?).getD 0)).toNat).toInt = ((t[i]?).getD 0 : Nat) := by
  have small : (t[i]?).getD 0 < 256 := by
    cases e : t[i]? with
    | none => decide
    | some n => exact Nat.le_of_ble_eq_true (List.all_eq_true.mp h n (List.mem_of_getElem? e))
  refine ⟨small, ?_⟩
  rw [BitVec.toInt_eq_toNat_of_lt] <;> rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] <;> omega

theorem len_byte (i : Nat) : (lenTable[i]?).getD 0 < 256 ∧ (BitVec.ofNat 64 (BitVec.ofNat 8 ((lenTable[i]?).getD 0)).toNat).toInt = ((lenTable[i]?).getD 0 : Nat) :=
  table_byte lenTable (by decide +kernel) i

theorem add_byte (i : Nat) (k : Int) (h : 0 ≤ k ∧ k < 1000) :
    (BitVec.ofInt 64 (k + ((lenTable[i]?).getD 0 : Nat))).toInt = k + ((lenTable[i]?).getD 0 : Nat) := by
  have := (len_byte i).1
  rw [BitVec.toInt_ofInt, Int.bmod_def]; omega

attribute [local irreducible] lenTable

theorem parts : (BitVec.ofInt 64 (16 + 32)).toInt = 48 ∧ (BitVec.ofInt 64 (16 + 0)).toInt = 16 ∧ (BitVec.ofInt 64 (8 + 48)).toInt = 56 ∧
    (BitVec.ofInt 64 (8 + 32)).toInt = 40 ∧ (BitVec.ofInt 64 (8 + 16)).toInt = 24 ∧ (BitVec.ofInt 64 (8 + 0)).toInt = 8 := by decide

theorem bvLen64_eq (x : BitVec 64) : bvLen64 x = bitLen x.toNat := by
  rw [← natLen64_eq x.toNat x.isLt]
  have n1 : (4294967296 : BitVec 64).toNat = 4294967296 := rfl
  have n2 : (65536 : BitVec 64).toNat = 65536 := rfl
  have n3 : (256 : BitVec 64).toNat = 256 := rfl
  simp only [bvLen64, natLen64, ge_iff_le, BitVec.le_def, BitVec.toNat_ushiftRight, len_byte, n1, n2, n3]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Int.ofNat_eq_coe, parts]
  (repeat' split) <;> rw [add_byte] <;> omega

theorem bvLen32_eq (x : BitVec 32) : bvLen32 x = bitLen x.toNat := by
  rw [← natLen32_eq x.toNat x.isLt]
  have n2 : (65536 : BitVec 32).toNat = 65536 := rfl
  have n3 : (256 : BitVec 32).toNat = 256 := rfl
  simp only [bvLen32, natLen32, ge_iff_le, BitVec.le_def, BitVec.toNat_ushiftRight, len_byte, n2, n3]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Int.ofNat_eq_coe, parts]
  (repeat' split) <;> rw [add_byte] <;> omega

theorem place64 (y : BitVec 64) : ((y * 285870213051353865) >>> 58).toNat = (y.toNat * 285870213051353865 % 18446744073709551616) >>> 58 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul]; rfl

theorem bvZeros64_eq (x : BitVec 64) : bvZeros64 x = lowZeros 64 x.toNat := by
  rw [← natZeros64_eq x.toNat x.isLt]
  by_cases h : x = 0
  · subst h; decide +kernel
  · have : x.toNat ≠ 0 := fun k => h (BitVec.eq_of_toNat_eq k)
    rw [bvZeros64, natZeros64, if_neg h, if_neg this, (table_byte zerosTable64 (by decide +kernel) _).2]
    rw [BitVec.toNat_ofNat, place64, BitVec.toNat_and, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl

theorem place32 (y : BitVec 32) : ((y * 125613361) >>> 27).toNat = (y.toNat * 125613361 % 4294967296) >>> 27 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul]; rfl

theorem bvZeros32_eq (x : BitVec 32) : bvZeros32 x = lowZeros 32 x.toNat := by
  rw [← natZeros32_eq x.toNat x.isLt]
  by_cases h : x = 0
  · subst h; decide +kernel
  · have : x.toNat ≠ 0 := fun k => h (BitVec.eq_of_toNat_eq k)
    rw [bvZeros32, natZeros32, if_neg h, if_neg this, (table_byte zerosTable32 (by decide +kernel) _).2]
    rw [BitVec.toNat_ofNat, place32, BitVec.toNat_and, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl

theorem bvOnes32_eq (x : BitVec 32) : bvOnes32 x = countOnes 32 x.toNat := by
  rw [← natOnes32_eq x.toNat x.isLt]
  simp only [bvOnes32, natOnes32, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, BitVec.toNat_and, Int.ofNat_eq_coe]
  rw [BitVec.toInt_eq_toNat_of_lt] <;> rw [BitVec.toNat_ofNat]
  · simp only [Nat.reducePow, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.reduceMod]; omega
  · omega

/-! ### Using the results -/

theorem lowZeros_bit (h : lowZeros n x < n) (k : x < 2 ^ n) : x.testBit (lowZeros n x) = true := by
  have hx : x ≠ 0 := fun e => by rw [e, lowZeros_zero] at h; omega
  have := (lowZeros_spec n x k hx).2
  generalize lowZeros n x = m at *
  rw [Nat.pow_succ] at this
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have half := Nat.mod_mul_right_div_self x (2 ^ m) 2
  rw [this, Nat.div_self (Nat.two_pow_pos m)] at half
  simp [← half]

/-- One case for each value of `bitLen x`. -/
theorem bitLen_cases {P : Prop} (n x : Nat) (h : x < 2 ^ n) (zero : x = 0 → bitLen x = 0 → P)
    (more : ∀ k, k < n → 2 ^ k ≤ x → x < 2 ^ (k + 1) → bitLen x = k + 1 → P) : P := by
  by_cases hx : x = 0
  · exact zero hx (bitLen_zero.mpr hx)
  · have low := bitLen_low hx
    have high := bitLen_high x
    have le := bitLen_le h
    have some : bitLen x ≠ 0 := fun h => hx (bitLen_zero.mp h)
    refine more (bitLen x - 1) (by omega) low ?_ (by omega)
    rwa [show bitLen x - 1 + 1 = bitLen x by omega]

/-- One case for each value of `lowZeros n x`. -/
theorem lowZeros_cases {P : Prop} (n x : Nat) (h : x < 2 ^ n) (zero : x = 0 → lowZeros n x = n → P)
    (more : ∀ k, k < n → x % 2 ^ (k + 1) = 2 ^ k → x ≠ 0 → lowZeros n x = k → P) : P := by
  by_cases hx : x = 0
  · exact zero hx (by rw [hx, lowZeros_zero])
  · have := lowZeros_spec n x h hx
    exact more _ this.1 this.2 hx rfl

theorem below_step {P : Nat → Prop} (n : Nat) (last : P n) (rest : ∀ k, k < n → P k) (k : Nat) (h : k < n + 1) : P k :=
  if e : k = n then e ▸ last else rest k (by omega)

-- Nothing else needs to look into these, and comparing them step by step takes long.
attribute [irreducible] bitLen lowZeros countOnes natLen64 natLen32 natZeros64 natZeros32 natOnes64 natOnes32
  bvLen64 bvLen32 bvZeros64 bvZeros32 bvOnes64 bvOnes32

/-- What the code of math/bits returns, as a number that says something about the input. -/
syntax "word_counts" (Lean.Parser.Tactic.location)? : tactic
macro_rules | `(tactic| word_counts $[$l]?) => `(tactic| simp (disch := word_bound) only [natLen64_eq, natLen32_eq, natZeros64_eq, natZeros32_eq, natOnes64_eq, natOnes32_eq,
  bvLen64_eq, bvLen32_eq, bvZeros64_eq, bvZeros32_eq, bvOnes64_eq, bvOnes32_eq, Int.toNat_natCast] $[$l]?)

/-- The code of the functions, with the numbers that they return. -/
def codes : List (Name × (Nat → Nat)) := [(``natLen64, bitLen), (``natLen32, bitLen), (``natZeros64, lowZeros 64), (``natZeros32, lowZeros 32), (``natOnes64, countOnes 64), (``natOnes32, countOnes 32),
  (``bvLen64, bitLen), (``bvLen32, bitLen), (``bvZeros64, lowZeros 64), (``bvZeros32, lowZeros 32), (``bvOnes64, countOnes 64), (``bvOnes32, countOnes 32)]

/-- The number that a count of a constant is. -/
def knownCount? (e : Expr) : SimpM (Option (Expr × Expr)) := do
  let prove (value : Expr) := return some (value, ← mkDecideProof (← mkEq e value))
  let number (x : Expr) : SimpM (Option Nat) := do
    if let some n ← Nat.fromExpr? x then return some n
    return (← BitVec.fromExpr? x).map (·.2.toNat)
  match e.getAppFnArgs with
  | (``bitLen, #[x]) => do
    let some n ← number x | return none
    prove (toExpr (bitLen n))
  | (``lowZeros, #[w, x]) => do
    let (some w, some n) := (w.nat?, ← number x) | return none
    prove (toExpr (lowZeros w n))
  | (``countOnes, #[w, x]) => do
    let (some w, some n) := (w.nat?, ← number x) | return none
    prove (toExpr (countOnes w n))
  | (f, #[x]) => do
    let some (_, count) := codes.find? (·.1 == f) | return none
    let some n ← number x | return none
    prove (toExpr (count n : Int))
  | _ => return none

simproc_decl count_known (_) := fun e => do
  let .const f _ := e.getAppFn | return .continue
  unless f.getPrefix == `RuleWords do return .continue
  let some (r, p) ← knownCount? e | return .continue
  return .done { expr := r, proof? := some p }

/-- Use the value of a count, and calculate what is known then. -/
macro "count_values" : tactic => `(tactic| simp only [*, count_known, Int.cast_ofNat_Int, Int.reduceSub, Int.reduceAdd, Int.reduceToNat, Int.reduceLT, Int.reduceLE, BitVec.reduceOfInt, BitVec.reduceToInt,
    BitVec.reduceSub, BitVec.reduceAdd, BitVec.reduceAnd, BitVec.reduceNot, BitVec.reduceHShiftLeft, BitVec.reduceShiftLeft, Int.reduceMod, Int.reduceTDiv, Int.reduceEq, BitVec.reduceToNat, BitVec.reduceOfNat, BitVec.ofNat_eq_ofNat, Int.toNat_natCast, Nat.min_def, Nat.reduceLeDiff, Nat.reducePow, Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT,
    Nat.reduceDiv, Nat.reduceAnd, Nat.reduceShiftLeft, Nat.shiftRight_eq_div_pow, ge_iff_le, gt_iff_lt, decide_true, decide_false, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, not_true_eq_false, not_false_eq_true] at *)

def counts (e : Expr) : Bool :=
  e.isAppOfArity ``bitLen 1 || e.isAppOfArity ``lowZeros 2 || e.isAppOfArity ``countOnes 2 || e.getAppNumArgs == 1 && codes.any (e.isAppOf ·.1)

/-- Split on a condition of an `if` that no count decides. What comes after this has
to be done again for each value of a count. -/
elab "split_plain" : tactic => do
  let goal ← instantiateMVars (← getMainTarget)
  let some e := goal.find? fun e => e.isAppOfArity ``ite 5 && !e.hasLooseBVars && ((e.getArg! 1).find? fun x => counts x || x.isAppOf ``ite).isNone
    | throwError "no if"
  let c ← withMainContext <| Term.exprToSyntax (e.getArg! 1)
  evalTactic (← `(tactic| (by_cases h : $c <;> simp only [h, ↓reduceIte] <;> (try count_values))))

/-- Go through the values of a count. -/
elab "count_cases" : tactic => do
  -- A count that depends on another one has a known value after that one has.
  let some e := (← RuleArithmetic.allTerms).find? fun e => counts e && !e.hasLooseBVars && !e.hasMVar && (e.appArg!.find? counts).isNone
    | throwError "no count"
  let mut e := e
  if let some (f, _) := codes.find? (e.isAppOf ·.1) then
    let (lemm, same) := (mkIdent (f.appendAfter "_eq"), mkIdent `same_count)
    let x ← withMainContext <| Term.exprToSyntax e.appArg!
    let nat ← withMainContext do return (← inferType e.appArg!).isConstOf ``Nat
    evalTactic (← if nat then `(tactic| have $same := $lemm $x (by word_bound)) else `(tactic| have $same := $lemm $x))
    let type ← withMainContext do instantiateMVars (← getLocalDeclFromUserName `same_count).type
    let some (_, _, r) := type.eq? | throwError "no count"
    evalTactic (← `(tactic| (rw [$same:ident] at *; clear $same)))
    e := r.appArg!
  let x ← withMainContext <| Term.exprToSyntax e.appArg!
  let some n := if e.isAppOf ``lowZeros then (e.getArg! 0).nat? else some 64 | throwError "no width"
  let lemm := mkIdent (if e.isAppOf ``bitLen then ``bitLen_cases else ``lowZeros_cases)
  evalTactic (← `(tactic| refine $lemm $(quote n) $x (by word_bound) ?_ ?_))
  let [zero, more] ← getUnsolvedGoals | throwError "no cases"
  let mut goals := #[zero]
  let mut rest := more
  for _ in [0:n] do
    setGoals [rest]
    evalTactic (← `(tactic| refine below_step _ ?_ ?_))
    let [g, r] ← getUnsolvedGoals | throwError "no cases"
    goals := goals.push g
    rest := r
  setGoals [rest]
  evalTactic (← `(tactic| exact fun _ h => absurd h (Nat.not_lt_zero _)))
  setGoals goals.toList
  evalTactic (← `(tactic| all_goals (intros; count_values)))

theorem lowZeros_some (n x : Nat) (h : x < 2 ^ n) (k : x ≠ 0) : lowZeros n x < n ∧ x.testBit (lowZeros n x) = true :=
  have small := (lowZeros_spec n x h k).1
  ⟨small, lowZeros_bit small h⟩

/-- State what is always known about the counts. -/
elab "count_facts" : tactic => do
  for e in ← RuleArithmetic.allTerms do
    if e.hasLooseBVars then continue
    let small (n x : Expr) := do RuleArithmetic.linear? (← mkAppM ``LT.lt #[x, toExpr (2 ^ (n.nat?.getD 64) : Nat)])
    withMainContext do match e.getAppFnArgs with
    | (``countOnes, #[n, x]) =>
      RuleArithmetic.learn (mkAppM ``countOnes_le #[n, x])
      if let some h ← small n x then RuleArithmetic.learn (mkAppM ``countOnes_zero #[n, x, h])
    | (``lowZeros, #[n, x]) =>
      RuleArithmetic.learn (mkAppM ``lowZeros_le #[n, x])
      if let some h ← small n x then RuleArithmetic.learn (mkAppM ``lowZeros_some #[n, x, h])
    | (``bitLen, #[x]) =>
      for n in [32, 64] do
        if let some h ← small (toExpr n) x then
          RuleArithmetic.learn (mkAppOptM ``bitLen_le #[x, toExpr n, h])
          return
    | _ => return

macro "word_close" : tactic => `(tactic| (
  (try word_indexes at *) <;> (try word_reads at *) <;>
  first
  | (word_bits; done)
  | ((try word_parts at *) <;> (try word_numbers at *) <;> (try word_powers) <;> first | omega | (add_facts; omega))))

macro "words" : tactic => `(tactic| first
  | word_close
  | ((try simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at *) <;> word_exact at * <;> word_close)
  | (count_facts; word_close)
  | (count_cases <;> (repeat' split_if) <;> first | omega | word_bound | word_close))

/-! ### A place in a list of words

A number of a bit is the index of its word times the size of a word, plus a place
in that word. All three are signed numbers. -/

theorem wrap_index (x : Int) (h : -9223372036854775808 ≤ x ∧ x < 9223372036854775808) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]; omega

theorem shift_index (x : Int) (k : Nat) : BitVec.ofInt 64 x <<< k = BitVec.ofInt 64 (x * (2 ^ k : Nat)) := by
  rw [BitVec.ofInt_mul, BitVec.shiftLeft_eq_mul_twoPow]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_twoPow, BitVec.toNat_ofInt]
  omega

theorem mask_index (x : Int) (b : Nat) (h : b < 64) : (BitVec.ofInt 64 x &&& BitVec.ofInt 64 ((2 ^ b - 1 : Nat) : Int)).toInt = x % (2 ^ b : Nat) := by
  have pos := Nat.two_pow_pos b
  have big : 2 ^ b ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  have value : (BitVec.ofInt 64 x &&& BitVec.ofInt 64 ((2 ^ b - 1 : Nat) : Int)).toNat = (x % 18446744073709551616).toNat % 2 ^ b := by
    rw [BitVec.toNat_and, BitVec.toNat_ofInt, BitVec.toNat_ofInt, ← Nat.and_two_pow_sub_one_eq_mod]
    congr 1
    omega
  have less := Nat.mod_lt (x % 18446744073709551616).toNat pos
  rw [BitVec.toInt_eq_toNat_cond, if_pos (by omega), value]
  have := Int.emod_emod_of_dvd x (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 (show b ≤ 64 by omega)))
  rw [Int.natCast_emod, Int.toNat_of_nonneg (by omega)]
  exact this

simproc_decl mask_indexes (BitVec.toInt _) := fun e => do
  let (``HAnd.hAnd, #[_, _, _, _, x, y]) := e.appArg!.getAppFnArgs | return .continue
  let (``BitVec.ofInt, #[_, x]) := x.getAppFnArgs | return .continue
  let (``BitVec.ofInt, #[_, c]) := y.getAppFnArgs | return .continue
  let some c := c.int? | return .continue
  let b := (c.toNat + 1).log2
  unless 0 < c && b < 64 && c.toNat + 1 == 2 ^ b do return .continue
  let p ← mkAppM ``mask_index #[x, toExpr b, ← mkDecideProof (← mkAppM ``LT.lt #[toExpr b, mkNatLit 64])]
  let r ← mkAppM ``HMod.hMod #[x, toExpr (2 ^ b : Int)]
  return .done { expr := r, proof? := some (← mkExpectedTypeHint p (← mkEq e r)) }

theorem const_one (i : Nat) : (1#64).getLsbD i = decide (i = 0) := by
  rw [run_bits 1 0 1 i rfl]; exact decide_eq_decide.mpr ⟨fun _ => by omega, fun _ => by omega⟩

theorem bit_set (x : BitVec 64) (n : Nat) (h : n < 64) : x &&& 1#64 <<< n = 0#64 ↔ x.getLsbD n = false := by
  have one (i : Nat) : (1#64 <<< n).getLsbD i = decide (i = n ∧ i < 64) := by
    rw [BitVec.getLsbD_shiftLeft, const_one]
    by_cases i < 64 <;> by_cases i < n <;> simp [*] <;> omega
  constructor
  · intro e
    have := congrArg (·.getLsbD n) e
    simpa only [BitVec.getLsbD_and, one, h, and_self, decide_true, Bool.and_true, BitVec.getLsbD_zero] using this
  · intro e
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, one, BitVec.getLsbD_zero]
    by_cases c : i = n
    · subst c; rw [e, Bool.false_and]
    · rw [decide_eq_false (fun k => c k.1), Bool.and_false]

theorem zero_word (x : BitVec 64) : x = 0#64 ↔ x.toNat = 0 := by rw [BitVec.toNat_eq]; rfl

/-- `RuleArithmetic.linear?` for the few questions that are worth more time. -/
def linearLong? (p : Expr) : TacticM (Option Expr) := withMainContext do
  let saved ← saveState
  tryCatchRuntimeEx
    (withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := 20000 * 1000 }) do
      let m ← mkFreshExprSyntheticOpaqueMVar p
      unless (← Tactic.run m.mvarId! (evalTactic (← `(tactic| omega)))).isEmpty do throwError "open goals"
      return some (← instantiateMVars m))
    (fun _ => do saved.restore; return none)

/-- Where two places in a list or in a word are the same number, write one of them. -/
elab "same_places" : tactic => do
  let mut places : Array (Expr × Expr) := #[]
  for e in ← RuleArithmetic.allTerms do
    if e.hasLooseBVars then continue
    match e.getAppFnArgs with
    | (``GetElem?.getElem?, #[_, _, _, _, _, l, i]) => places := places.push (l, i)
    | (``BitVec.getLsbD, #[w, _, i]) => places := places.push (w, i)
    | _ => continue
  let mut done : Array (Expr × Expr) := #[]
  for (l, i) in places do
    if done.contains (l, i) then continue
    let mut known := false
    for (k, j) in done do
      if known || k != l then continue
      if let some h ← linearLong? (← mkEq i j) then
        known := true
        RuleArithmetic.replaceBy (do mkExpectedTypeHint h (← mkEq i j))
    unless known do done := done.push (l, i)

macro "word_places" : tactic => `(tactic| (
  (try subst_vars)
  (try simp only [BitVec.ofNat_eq_ofNat, shift_index, mask_indexes, Nat.reducePow, Nat.reduceLT, ↓reduceIte, Int.shiftRight_eq_div_pow, Int.cast_ofNat_Int] at *)
  (try word_counts at *)
  -- What is known about a count has to name the same index as the count later does.
  (try simp (disch := omega) only [wrap_index] at *)
  (try count_facts)
  (repeat' split_if) <;> (try (exfalso; omega)) <;>
  (try simp (disch := omega) only [wrap_index, bit_set, ne_eq] at *) <;>
  (try simp only [zero_word] at *) <;>
  (try each_bit at *) <;>
  (try same_places) <;>
  first | omega | grind))

/-- What the search for loops learns about these functions. -/
macro "word_facts" : tactic => `(tactic| (
  (try simp only [mask_indexes] at *) <;> (try word_counts at *) <;> (try count_facts) <;>
  (try simp only [BitVec.testBit_toNat, ne_eq, BitVec.toNat_eq] at *)))
macro "word_fits" : tactic => `(tactic| fail "these functions accept everything")
macro "word_rule" : tactic => `(tactic| (word_facts; (repeat' split_if) <;> word_close))

/-- Show that the function `n` in a model is `known`. If it is not, the proofs use its code. -/
def linkCount (n : Name) (nat bv : Name) : Command.CommandElabM Unit := do
  let impl := n ++ `implementation
  let some (.defnInfo d) := (← getEnv).find? impl | return
  let known := mkConst (if d.type.isArrow && d.type.bindingDomain!.isConstOf ``Nat then nat else bv)
  let add (value : Expr) := do
    let type := mkApp3 (mkConst ``Eq [1]) d.type (mkConst impl) value
    addDecl (.thmDecl { name := n ++ `counted, levelParams := [], type, value := mkApp2 (mkConst ``Eq.refl [1]) d.type (mkConst impl) })
  Command.liftCoreM do try add known catch _ => add d.value

elab "link_len64 " n:ident : command => linkCount n.getId ``natLen64 ``bvLen64
elab "link_len32 " n:ident : command => linkCount n.getId ``natLen32 ``bvLen32
elab "link_trailingzeros64 " n:ident : command => linkCount n.getId ``natZeros64 ``bvZeros64
elab "link_trailingzeros32 " n:ident : command => linkCount n.getId ``natZeros32 ``bvZeros32
elab "link_onescount64 " n:ident : command => linkCount n.getId ``natOnes64 ``bvOnes64
elab "link_onescount32 " n:ident : command => linkCount n.getId ``natOnes32 ``bvOnes32

end RuleWords
