import RuleText
import RuleSplit

/- Facts for proofs about texts and lists that a loop builds piece by piece:
   how far a pass of `range` over a string gets, and how a built text starts and
   ends. The search in rule_loop.lean finds out which facts are true of a loop. -/
namespace RuleBuilt
open Lean Meta Elab Tactic RuleArithmetic

/-! ### Characters of a string -/

/-- A character takes one to four bytes, all of them in the string. -/
theorem decode_size (xs : List (BitVec 8)) (h : 0 < xs.length) :
    1 ≤ (RuleText.decode xs).2 ∧ (RuleText.decode xs).2 ≤ 4 ∧ (RuleText.decode xs).2 ≤ xs.length := by
  have inside (i : Nat) : ¬ 128 ≤ ((xs[i]?.map BitVec.toNat).getD 0) ∨ i < xs.length := by
    by_cases out : i < xs.length
    · exact .inr out
    · exact .inl (by rw [List.getElem?_eq_none (by omega)]; simp)
  have h1 := inside 1
  have h2 := inside 2
  have h3 := inside 3
  have full : xs.isEmpty = false := by cases xs <;> simp at h ⊢
  simp only [RuleText.decode, full, Bool.false_eq_true, if_false]
  repeat' split
  all_goals simp only []
  all_goals omega

/-- A character is less than 128 if and only if its byte is, and then it is its byte. -/
theorem decode_byte (xs : List (BitVec 8)) (h : 0 < xs.length) :
    (((xs[0]?).getD 0).toNat < 128 ∧ RuleText.decode xs = (((xs[0]?).getD 0).toNat, 1)) ∨
      (128 ≤ ((xs[0]?).getD 0).toNat ∧ 128 ≤ (RuleText.decode xs).1 ∧ (RuleText.decode xs).1 ≤ 1114111) := by
  match xs, h with
  | a :: s, _ =>
    have := a.isLt
    by_cases small : a.toNat < 128
    · exact .inl ⟨small, RuleText.decode_ascii a s small⟩
    · refine .inr ⟨by simp; omega, ?_⟩
      simp only [RuleText.decode]
      repeat' split
      all_goals simp_all
      all_goals omega

theorem next_offset (xs : List (BitVec 8)) (i : Int) :
    (RuleText.nextOffset xs i = i ∧ (i < 0 ∨ (xs.length : Int) ≤ i)) ∨
      (0 ≤ i ∧ i + 1 ≤ RuleText.nextOffset xs i ∧ RuleText.nextOffset xs i ≤ i + 4 ∧ RuleText.nextOffset xs i ≤ xs.length) := by
  unfold RuleText.nextOffset
  by_cases neg : i < 0
  · simp [neg]
  rw [if_neg neg]
  by_cases past : (xs.length : Int) ≤ i
  · rw [List.drop_of_length_le (by omega)]
    exact .inl ⟨by simp [RuleText.decode], .inr past⟩
  · have := decode_size (xs.drop i.toNat) (by simp; omega)
    simp only [List.length_drop] at this
    omega

theorem rune_at (xs : List (BitVec 8)) (i : Int) :
    (RuleText.runeAt xs i = 65533 ∧ (i < 0 ∨ (xs.length : Int) ≤ i)) ∨
      (((xs[i.toNat]?).getD 0).toNat < 128 ∧ RuleText.runeAt xs i = ((xs[i.toNat]?).getD 0).toNat ∧ RuleText.nextOffset xs i = i + 1) ∨
      (128 ≤ ((xs[i.toNat]?).getD 0).toNat ∧ 128 ≤ RuleText.runeAt xs i ∧ RuleText.runeAt xs i ≤ 1114111) := by
  unfold RuleText.runeAt RuleText.nextOffset
  by_cases neg : i < 0
  · simp [neg]
  rw [if_neg neg, if_neg neg]
  by_cases past : (xs.length : Int) ≤ i
  · rw [List.drop_of_length_le (by omega)]
    exact .inl ⟨by simp [RuleText.decode], .inr past⟩
  · have := decode_byte (xs.drop i.toNat) (by simp; omega)
    simp only [List.getElem?_drop, Nat.add_zero] at this
    rcases this with ⟨a, b⟩ | ⟨a, b, c⟩
    · exact .inr (.inl ⟨a, by rw [b], by rw [b]; rfl⟩)
    · exact .inr (.inr ⟨a, by omega, by omega⟩)

/-- Add where the next character of a string starts, and what is known about a
character. The model has its own copies of the functions in RuleText. -/
elab "rune_facts" : tactic => do
  let mut new := false
  for (name, copy, fact) in [(`Vergo.nextOffset, ``RuleText.nextOffset, ``next_offset), (`Vergo.runeAt, ``RuleText.runeAt, ``rune_at)] do
    let mut seen := #[]
    for e in ← allTerms do
      unless e.isAppOfArity name 2 && !e.hasLooseBVars && !seen.contains e do continue
      seen := seen.push e
      new := true
      learn do
        let proof := mkAppN (mkConst fact) e.getAppArgs
        let own (n : Name) : Name := if n == copy then name else if n == ``RuleText.nextOffset then `Vergo.nextOffset else n
        mkExpectedTypeHint proof ((← inferType proof).replace fun
          | .const n us => if own n != n then some (.const (own n) us) else none
          | _ => none)
  unless new do throwError "no characters"

/-! ### Which bytes a loop appends -/

theorem every_byte (P : BitVec 8 → Prop) [∀ c, Decidable (P c)]
    (h : ((List.range 256).all fun n => decide (P (BitVec.ofNat 8 n))) = true) (c : BitVec 8) : P c := by
  have h := List.all_eq_true.mp h c.toNat (List.mem_range.mpr c.isLt)
  simpa using h

/-- A loop appends `value`, which it makes from `byte`, under the conditions
`conds` about this byte. `says` is what is true of the value, and `proof` proves
this for every byte that meets the conditions. -/
structure ByteCase where
  value : Expr
  byte : Expr
  conds : Array Expr
  says : Expr
  proof : Expr

/-- `x` is in one of the ranges. -/
def inRanges (ranges : Array (Nat × Nat)) (x : Expr) : MetaM Expr := do
  let parts ← ranges.mapM fun (lo, hi) => do
    return mkAnd (← mkAppM ``LE.le #[toExpr lo, x]) (← mkAppM ``LT.lt #[x, toExpr hi])
  return parts.pop.foldr mkOr parts.back!

/-- Work out `value`, a function of a byte, for each byte that meets the
conditions. Lean tries all 256 bytes, so this also works for a table. -/
def byteCase? (conds states : Array Expr) (value : Expr) : MetaM (Option ByteCase) := do
  let changes (e : Expr) := states.any (e.containsFVar ·.fvarId!)
  unless changes value && (← whnfR (← inferType value)).isAppOf ``BitVec do return none
  let byte := mkApp (mkConst ``BitVec) (toExpr 8)
  let some b ← (argsFirst value #[]).findM? fun e => do
      if e.isAppOfArity ``Option.getD 3 && changes e then isDefEq (← inferType e) byte else return false
    | return none
  withLocalDeclD `c byte fun c => do
    let alone (e : Expr) := e.replace fun x => if x == b then some c else none
    let closed (e : Expr) := !(e.replaceFVar c (mkConst ``Unit.unit)).hasFVar
    let v := alone value
    unless closed v do return none
    let conds := conds.filter fun e => let e := alone e; e.containsFVar c.fvarId! && closed e
    let tests ← conds.mapM fun e => mkDecide (alone e)
    let result ← mkLambdaFVars #[c] (← mkAppM ``BitVec.toNat #[v])
    let tests ← tests.mapM (mkLambdaFVars #[c] ·)
    let env ← getEnv
    let mut found : Std.HashSet Nat := {}
    for n in [0:256] do
      let n := mkApp2 (mkConst ``BitVec.ofNat) (toExpr 8) (toExpr n)
      let mut met := true
      for t in tests do
        let value ← ofExceptKernelException (Kernel.whnf env {} (mkApp t n))
        if value.isConstOf ``Bool.false then met := false; break
        unless value.isConstOf ``Bool.true do return none
      unless met do continue
      let some k := (← ofExceptKernelException (Kernel.whnf env {} (mkApp result n))).rawNatLit? | return none
      found := found.insert k
    let mut ranges : Array (Nat × Nat) := #[]
    for k in found.toArray.qsort (· < ·) do
      match ranges.back? with
      | some (lo, hi) => ranges := if hi == k then ranges.pop.push (lo, k + 1) else ranges.push (k, k + 1)
      | none => ranges := #[(k, k + 1)]
    if ranges.isEmpty || ranges.size > 6 || ranges == #[(0, 256)] then return none
    let says ← withLocalDeclD `x (← inferType value) fun x => do
      mkLambdaFVars #[x] (← inRanges ranges (← mkAppM ``BitVec.toNat #[x]))
    let P ← mkLambdaFVars #[c] (← (conds.map alone).foldrM (mkArrow · ·) (says.beta #[v]))
    let dec ← synthInstance (← withLocalDeclD `c byte fun c => do mkForallFVars #[c] (mkApp (mkConst ``Decidable) (P.beta #[c])))
    let proof := mkApp3 (mkConst ``every_byte) P dec (← mkEqRefl (mkConst ``Bool.true))
    let type ← withLocalDeclD `c byte fun c => do mkForallFVars #[c] (P.beta #[c])
    return some ⟨value, b, conds, says, ← mkExpectedTypeHint proof type⟩

end RuleBuilt
