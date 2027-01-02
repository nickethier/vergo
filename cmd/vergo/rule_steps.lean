import RuleArithmetic
import Lean.Elab.Tactic.Omega

/- Runs the code of a rule step by step, as Go does, for rules without loops.
   The other proofs first unfold every function and then look at the cases. That
   repeats a struct wherever the code reads one of its fields, so a struct that
   several calls change, one after another, grows with each call. Here each call
   gets a struct in its simplest form, and a condition that is known already has
   only one case. Every step is an equation that Lean checks. -/
namespace RuleSteps
open Lean Meta Elab Tactic RuleArithmetic

theorem skip_yes {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : c → a = b) : ite c a b = b := by
  split
  · exact h ‹c›
  · rfl
theorem skip_no {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : ¬ c → b = a) : ite c a b = a := by
  split
  · rfl
  · exact h ‹¬ c›
theorem has_cons' {α β : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (a : α) (b : β) (m : List (α × β)) (k : α) :
    (((a, b) :: m).lookup k).isSome = if k = a then true else (m.lookup k).isSome := by
  rw [look_cons]; split <;> rfl
theorem has_filter' {α β : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (a : α) (m : List (α × β)) (k : α) :
    ((m.filter fun e => !(e.1 == a)).lookup k).isSome = if k = a then false else (m.lookup k).isSome := by
  rw [look_filter]; split <;> rfl
theorem cast_min' (a b : Nat) : ((min a b : Nat) : Int) = min (a : Int) b := by omega
theorem cast_sub' (a b : Nat) : ((a - b : Nat) : Int) = max ((a : Int) - b) 0 := by omega
/- A number put together from its bytes, as binary.BigEndian.PutUint32 and Uint32
do. The two byte orders give the same term. -/
set_option linter.unusedSimpArgs false in
theorem bytes2 (g : BitVec 16) :
    BitVec.ofNat 16 (BitVec.ofNat 8 g.toNat).toNat |||
      BitVec.ofNat 16 (BitVec.ofNat 8 (g >>> 8).toNat).toNat <<< 8 = g := by
  simp only [BitVec.ofNat_toNat]
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  generalize g.getLsbD = f
  have c : (0 ≤ i ∧ i < 8) ∨ (8 ≤ i ∧ i < 16) := by omega
  rcases c with c | c
  · simp [h, show i < 8 by omega]
  · simp [h, show ¬ i < 8 by omega, show i - 8 < 8 by omega, show i - 8 < 16 by omega, show 8 + (i - 8) = i by omega]

set_option linter.unusedSimpArgs false in
theorem bytes4 (g : BitVec 32) :
    BitVec.ofNat 32 (BitVec.ofNat 8 g.toNat).toNat |||
      BitVec.ofNat 32 (BitVec.ofNat 8 (g >>> 8).toNat).toNat <<< 8 |||
      BitVec.ofNat 32 (BitVec.ofNat 8 (g >>> 16).toNat).toNat <<< 16 |||
      BitVec.ofNat 32 (BitVec.ofNat 8 (g >>> 24).toNat).toNat <<< 24 = g := by
  simp only [BitVec.ofNat_toNat]
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  generalize g.getLsbD = f
  have c : (0 ≤ i ∧ i < 8) ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases c with c | c | c | c
  · simp [h, show i < 8 by omega, show i < 16 by omega, show i < 24 by omega]
  · simp [h, show ¬ i < 8 by omega, show i - 8 < 8 by omega, show i - 8 < 32 by omega, show 8 + (i - 8) = i by omega, show i < 16 by omega, show i < 24 by omega]
  · simp [h, show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega, show ¬ i < 16 by omega, show i - 16 < 8 by omega, show i - 16 < 32 by omega, show 16 + (i - 16) = i by omega, show i < 24 by omega]
  · simp [h, show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega, show ¬ i < 16 by omega, show ¬ i - 16 < 8 by omega, show ¬ i < 24 by omega, show i - 24 < 8 by omega, show i - 24 < 32 by omega, show 24 + (i - 24) = i by omega]

set_option linter.unusedSimpArgs false in
theorem bytes8 (g : BitVec 64) :
    BitVec.ofNat 64 (BitVec.ofNat 8 g.toNat).toNat |||
      BitVec.ofNat 64 (BitVec.ofNat 8 (g >>> 8).toNat).toNat <<< 8 |||
      BitVec.ofNat 64 (BitVec.ofNat 8 (g >>> 16).toNat).toNat <<< 16 |||
      BitVec.ofNat 64 (BitVec.ofNat 8 (g >>> 24).toNat).toNat <<< 24 |||
      BitVec.ofNat 64 (BitVec.ofNat 8 (g >>> 32).toNat).toNat <<< 32 |||
      BitVec.ofNat 64 (BitVec.ofNat 8 (g >>> 40).toNat).toNat <<< 40 |||
      BitVec.ofNat 64 (BitVec.ofNat 8 (g >>> 48).toNat).toNat <<< 48 |||
      BitVec.ofNat 64 (BitVec.ofNat 8 (g >>> 56).toNat).toNat <<< 56 = g := by
  simp only [BitVec.ofNat_toNat]
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  generalize g.getLsbD = f
  have c : (0 ≤ i ∧ i < 8) ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
  rcases c with c | c | c | c | c | c | c | c
  · simp [h, show i < 8 by omega, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega, show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
  · simp [h, show ¬ i < 8 by omega, show i - 8 < 8 by omega, show i - 8 < 64 by omega, show 8 + (i - 8) = i by omega, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega, show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
  · simp [h, show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega, show ¬ i < 16 by omega, show i - 16 < 8 by omega, show i - 16 < 64 by omega, show 16 + (i - 16) = i by omega, show i < 24 by omega, show i < 32 by omega, show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
  · simp [h, show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega, show ¬ i < 16 by omega, show ¬ i - 16 < 8 by omega, show ¬ i < 24 by omega, show i - 24 < 8 by omega, show i - 24 < 64 by omega, show 24 + (i - 24) = i by omega, show i < 32 by omega, show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
  · simp [h, show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega, show ¬ i < 16 by omega, show ¬ i - 16 < 8 by omega, show ¬ i < 24 by omega, show ¬ i - 24 < 8 by omega, show ¬ i < 32 by omega, show i - 32 < 8 by omega, show i - 32 < 64 by omega, show 32 + (i - 32) = i by omega, show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
  · simp [h, show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega, show ¬ i < 16 by omega, show ¬ i - 16 < 8 by omega, show ¬ i < 24 by omega, show ¬ i - 24 < 8 by omega, show ¬ i < 32 by omega, show ¬ i - 32 < 8 by omega, show ¬ i < 40 by omega, show i - 40 < 8 by omega, show i - 40 < 64 by omega, show 40 + (i - 40) = i by omega, show i < 48 by omega, show i < 56 by omega]
  · simp [h, show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega, show ¬ i < 16 by omega, show ¬ i - 16 < 8 by omega, show ¬ i < 24 by omega, show ¬ i - 24 < 8 by omega, show ¬ i < 32 by omega, show ¬ i - 32 < 8 by omega, show ¬ i < 40 by omega, show ¬ i - 40 < 8 by omega, show ¬ i < 48 by omega, show i - 48 < 8 by omega, show i - 48 < 64 by omega, show 48 + (i - 48) = i by omega, show i < 56 by omega]
  · simp [h, show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega, show ¬ i < 16 by omega, show ¬ i - 16 < 8 by omega, show ¬ i < 24 by omega, show ¬ i - 24 < 8 by omega, show ¬ i < 32 by omega, show ¬ i - 32 < 8 by omega, show ¬ i < 40 by omega, show ¬ i - 40 < 8 by omega, show ¬ i < 48 by omega, show ¬ i - 48 < 8 by omega, show ¬ i < 56 by omega, show i - 56 < 8 by omega, show i - 56 < 64 by omega, show 56 + (i - 56) = i by omega]
theorem has_nil' {α β : Type} [BEq α] (k : α) : (([] : List (α × β)).lookup k).isSome = false := rfl

theorem word_int (w : Nat) (x : Int) (h : 0 < w) (l : -(2 ^ (w - 1) : Nat) ≤ x) (u : x < (2 ^ (w - 1) : Nat)) :
    (BitVec.ofInt w x).toInt = x := by
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
  have p : (2 ^ (n + 1) : Nat) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  simp only [Nat.add_sub_cancel] at l u
  rw [p]
  have := Int.emod_emod_of_dvd x (Int.dvd_refl ((2 * 2 ^ n : Nat) : Int))
  generalize (2 ^ n : Nat) = k at *
  by_cases neg : 0 ≤ x
  · rw [Int.emod_eq_of_lt neg (by omega)]; split <;> omega
  · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]; split <;> omega
theorem word_nat (w n : Nat) (h : 0 < w) (u : n < 2 ^ (w - 1)) : (BitVec.ofNat w n).toInt = n := by
  rw [← BitVec.ofInt_natCast]
  exact word_int w n h (by omega) (by exact_mod_cast u)
theorem int_bounds {w : Nat} (x : BitVec w) : -(2 ^ (w - 1) : Nat) ≤ x.toInt ∧ x.toInt < (2 ^ (w - 1) : Nat) := by
  have := x.isLt
  rcases w with _ | n
  · simp [BitVec.toInt, BitVec.of_length_zero]
  · have p : (2 ^ (n + 1) : Nat) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    rw [BitVec.toInt]; simp only [Nat.add_sub_cancel]; rw [p] at *; split <;> omega
/-- Two ways to calculate one index. -/
theorem same_place {l : List α} {i j : Nat} {d : α} (h : i = j) : l[i]?.getD d = l[j]?.getD d := by rw [h]
theorem min_l {a b : Int} (h : a ≤ b) : min a b = a := Int.min_eq_left h
theorem min_r {a b : Int} (h : b ≤ a) : min a b = b := Int.min_eq_right h
theorem max_l {a b : Int} (h : b ≤ a) : max a b = a := Int.max_eq_left h
theorem max_r {a b : Int} (h : a ≤ b) : max a b = b := Int.max_eq_right h
theorem nat_min_l {a b : Nat} (h : a ≤ b) : min a b = a := Nat.min_eq_left h
theorem nat_min_r {a b : Nat} (h : b ≤ a) : min a b = b := Nat.min_eq_right h

partial def comparesNumbers (e : Expr) : MetaM Bool := do
  match e.getAppFnArgs with
  | (``Not, #[p]) => comparesNumbers p
  | (``And, #[p, q]) | (``Or, #[p, q]) => return (← comparesNumbers p) && (← comparesNumbers q)
  | (``Eq, #[t, _, _]) | (``Ne, #[t, _, _]) | (``LT.lt, #[t, _, _, _]) | (``LE.le, #[t, _, _, _])
  | (``GT.gt, #[t, _, _, _]) | (``GE.ge, #[t, _, _, _]) => return t.isConstOf ``Int || t.isConstOf ``Nat
  | _ => return false

partial def _root_.Lean.Expr.collectOuter (e : Expr) (p : Expr → Bool) (out : Array Expr := #[]) : Array Expr :=
  if p e then (if out.contains e then out else out.push e) else match e with
  | .app f a => a.collectOuter p (f.collectOuter p out)
  | .lam _ t b _ | .forallE _ t b _ => b.collectOuter p (t.collectOuter p out)
  | .mdata _ b | .proj _ _ b => b.collectOuter p out
  | _ => out

/-- The words in `e` whose number omega would take apart. -/
def wordsIn (e : Expr) (found : Array Expr) : Array Expr :=
  let test (x : Expr) := (x.isAppOfArity ``BitVec.toNat 2 || x.isAppOfArity ``BitVec.toInt 2) && !x.hasLooseBVars
  Id.run do
    let mut out := found
    for x in (e.collectOuter test) do
      unless out.contains x do out := out.push x
    return out

/-- Prove a fact about whole numbers from the hypotheses. For omega, each word is
just a number of its size. The simplifier adds hypotheses of its own inside of a
branch and can use a result again outside of it, so those are left out. -/
def number? (p : Expr) : SimpM (Option Expr) := do
  let last := (← Simp.getContext).lctxInitIndices
  let saved ← Meta.saveState
  try
    let mut hyps : Array Expr := #[]
    for d in (← getLCtx) do
      unless d.isImplementationDetail || d.index >= last do
        if ← comparesNumbers (← instantiateMVars d.type) then hyps := hyps.push d.toExpr
    let mut goal ← instantiateMVars p
    for h in hyps.reverse do goal ← mkArrow (← instantiateMVars (← inferType h)) goal
    let words := wordsIn goal #[]
    let mut args : Array Expr := #[]
    for w in words do
      let x := w.getAppArgs[1]!
      let n := w.getAppArgs[0]!
      let t ← inferType w
      let isNat := w.isAppOf ``BitVec.toNat
      let low ← if isNat then mkAppM ``BitVec.isLt #[x] else mkAppM ``int_bounds #[x]
      let some size ← getNatValue? n | continue
      if size == 0 then continue
      let inside := goal
      goal ← withLocalDeclD `word t fun v => do
        let bound ← if isNat then mkLt v (mkNatLit (2 ^ size)) else
          pure (mkAnd (← mkLe (mkIntLit (-(2 ^ (size - 1) : Nat))) v) (← mkLt v (mkIntLit (2 ^ (size - 1) : Nat))))
        mkForallFVars #[v] (← mkArrow bound (inside.replace fun e => if e == w then some v else none))
      args := args ++ #[low, w]
    let g ← mkFreshExprSyntheticOpaqueMVar goal
    let start := (← getLCtx).numIndices
    let (_, g') ← g.mvarId!.intros
    let some g' ← g'.falseOrByContra | return some (mkAppN (← instantiateMVars g) (args.reverse ++ hyps))
    g'.withContext do
      let facts ← (← getLocalHyps).filterM fun h => return (← h.fvarId!.getDecl).index >= start
      Omega.omega facts.toList g' {}
    return some (mkAppN (← instantiateMVars g) (args.reverse ++ hyps))
  catch _ =>
    saved.restore
    return none

def rewriteIf (name : Name) (args : Array Expr) (conditions : Nat) : SimpM (Option Simp.Result) := do
  let mut h := mkAppN (mkConst name) args
  for _ in [:conditions] do
    let .forallE _ p _ _ ← whnfR (← inferType h) | return none
    let some q ← number? (← instantiateMVars p) | return none
    h := mkApp h q
  let some (_, _, new) := (← inferType h).eq? | return none
  return some { expr := new, proof? := some h }

simproc_decl wordInt (BitVec.toInt _) := fun e => do
  match e.getAppArgs[1]!.getAppFnArgs with
  | (``BitVec.ofInt, #[w, x]) =>
    let some n ← Nat.fromExpr? w | return .continue
    if n == 0 then return .continue
    let half := mkIntLit (2 ^ (n - 1) : Nat)
    let some l ← number? (← mkLe (mkIntLit (-(2 ^ (n - 1) : Nat))) x) | return .continue
    let some u ← number? (← mkLt x half) | return .continue
    let h := mkAppN (mkConst ``word_int) #[w, x, ← mkDecideProof (← mkLt (mkNatLit 0) w)]
    let .forallE _ p _ _ ← inferType h | return .continue
    let h := mkApp h (← mkExpectedTypeHint l p)
    let .forallE _ p _ _ ← inferType h | return .continue
    return .visit { expr := x, proof? := some (mkApp h (← mkExpectedTypeHint u p)) }
  | (``BitVec.ofNat, #[w, x]) =>
    let some n ← Nat.fromExpr? w | return .continue
    if n == 0 || (← Nat.fromExpr? x).isSome then return .continue
    let some u ← number? (← mkLt x (mkNatLit (2 ^ (n - 1)))) | return .continue
    let h := mkAppN (mkConst ``word_nat) #[w, x, ← mkDecideProof (← mkLt (mkNatLit 0) w)]
    let .forallE _ p _ _ ← inferType h | return .continue
    let h := mkApp h (← mkExpectedTypeHint u p)
    return .visit { expr := ← mkAppOptM ``Nat.cast #[mkConst ``Int, none, x], proof? := some h }
  | _ => return .continue

simproc_decl smaller (min _ _) := fun e => do
  let #[t, _, a, b] := e.getAppArgs | return .continue
  let names := if t.isConstOf ``Int then [``min_l, ``min_r] else if t.isConstOf ``Nat then [``nat_min_l, ``nat_min_r] else []
  for n in names do
    if let some r ← rewriteIf n #[a, b] 1 then return .visit r
  return .continue

simproc_decl larger (max _ _) := fun e => do
  let #[t, _, a, b] := e.getAppArgs | return .continue
  if t.isConstOf ``Int then
    for n in [``max_l, ``max_r] do
      if let some r ← rewriteIf n #[a, b] 1 then return .visit r
  return .continue

simproc_decl natInt (Nat.cast (Int.toNat _)) := fun e => do
  let some x := e.getAppArgs.back? | return .continue
  unless e.getAppArgs[0]!.isConstOf ``Int do return .continue
  if let some r ← rewriteIf ``Int.toNat_of_nonneg #[x.getAppArgs[0]!] 1 then return .visit r
  return .continue

/-- `ite c a b` is one of its branches, given a proof about `c`. -/
def choose (e proof : Expr) (yes : Bool) : MetaM Simp.Result := do
  let args := e.getAppArgs
  let h := mkAppN (mkConst (if yes then ``if_pos else ``if_neg) e.getAppFn.constLevels!) #[args[1]!, args[2]!, proof, args[0]!, args[3]!, args[4]!]
  return { expr := if yes then args[3]! else args[4]!, proof? := some h }

/-- One branch of an `if` about sizes. -/
simproc_decl knownIf (ite _ _ _) := fun e => do
  let #[_, c, _, _, _] := e.getAppArgs | return .continue
  if c.hasLooseBVars || !(← comparesNumbers c) then return .continue
  for yes in [true, false] do
    if let some h ← number? (if yes then c else mkNot c) then return .visit (← choose e h yes)
  return .continue

theorem most_and_l {w : Nat} (x y : BitVec w) {n : Nat} (h : x.toNat ≤ n) : (x &&& y).toNat ≤ n := by
  rw [BitVec.toNat_and]; exact Nat.le_trans Nat.and_le_left h
theorem most_and_r {w : Nat} (x y : BitVec w) {n : Nat} (h : y.toNat ≤ n) : (x &&& y).toNat ≤ n := by
  rw [BitVec.toNat_and]; exact Nat.le_trans Nat.and_le_right h
theorem most_or {w : Nat} (x y : BitVec w) {a b k : Nat} (h : x.toNat ≤ a) (h' : y.toNat ≤ b)
    (fits : a < 2 ^ k ∧ b < 2 ^ k) : (x ||| y).toNat ≤ 2 ^ k - 1 := by
  rw [BitVec.toNat_or]
  have := Nat.or_lt_two_pow (Nat.lt_of_le_of_lt h fits.1) (Nat.lt_of_le_of_lt h' fits.2)
  omega
theorem most_right {w : Nat} (x : BitVec w) (k : Nat) {a : Nat} (h : x.toNat ≤ a) : (x >>> k).toNat ≤ a / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right h
theorem most_left {w : Nat} (x : BitVec w) (k : Nat) {a : Nat} (h : x.toNat ≤ a) : (x <<< k).toNat ≤ a * 2 ^ k := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  exact Nat.le_trans (Nat.mod_le _ _) (Nat.mul_le_mul_right _ h)
theorem most_word {w : Nat} (x : BitVec w) {n : Nat} (h : 2 ^ w - 1 = n) : x.toNat ≤ n := by
  have := x.isLt; omega
theorem most_of (w : Nat) {n a : Nat} (h : n ≤ a) : (BitVec.ofNat w n).toNat ≤ a := by
  rw [BitVec.toNat_ofNat]; exact Nat.le_trans (Nat.mod_le _ _) h
theorem word_most (w : Nat) {n a : Nat} (h : n ≤ a) (fits : 0 < w ∧ a < 2 ^ (w - 1)) : (BitVec.ofNat w n).toInt = n :=
  word_nat w n fits.1 (Nat.lt_of_le_of_lt h fits.2)
theorem cast_below {n a b : Nat} (h : n ≤ a) (fits : a < b) : ((n : Int) < (b : Int)) = True := by
  simp only [eq_iff_iff, iff_true]; omega
theorem cast_positive (n : Nat) : (0 ≤ (n : Int)) = True := by simp only [eq_iff_iff, iff_true]; omega

theorem most_mod {w : Nat} (a : BitVec w) {c : BitVec w} {n : Nat} (h : c.toNat = n + 1) : (a % c).toNat ≤ n := by
  rw [BitVec.toNat_umod, h]; exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos n))

/-- The largest number that masks and shifts leave possible for a word, and the
proof of `x.toNat ≤ most`. -/
partial def most (x : Expr) : MetaM (Option (Nat × Expr)) := do
  let .app (.const ``BitVec _) w ← whnfR (← inferType x) | return none
  let some w ← getNatValue? w | return none
  let any : MetaM (Option (Nat × Expr)) := do
    let n := 2 ^ w - 1
    return some (n, mkApp4 (mkConst ``most_word) (mkNatLit w) x (mkNatLit n) (← mkEqRefl (mkNatLit n)))
  -- Such numbers matter only for indexes, and those are small.
  if w > 64 then return none
  if let some ⟨_, v⟩ ← getBitVecValue? x then
    let n := mkNatLit v.toNat
    return some (v.toNat, ← mkExpectedTypeHint (← mkAppM ``Nat.le_refl #[n]) (← mkLe (← mkAppM ``BitVec.toNat #[x]) n))
  match x.getAppFnArgs with
  | (``HAnd.hAnd, #[_, _, _, _, a, b]) =>
    let some (m, h) ← most a | return none
    let some (n, h') ← most b | return none
    if m ≤ n then return some (m, ← mkAppM ``most_and_l #[a, b, h]) else return some (n, ← mkAppM ``most_and_r #[a, b, h'])
  | (``HOr.hOr, #[_, _, _, _, a, b]) =>
    let some (m, h) ← most a | return none
    let some (n, h') ← most b | return none
    let k := if max m n == 0 then 0 else (max m n).log2 + 1
    let pow := mkNatPow (mkNatLit 2) (mkNatLit k)
    let fits ← mkDecideProof (mkAnd (← mkLt (mkNatLit m) pow) (← mkLt (mkNatLit n) pow))
    let l := 2 ^ k - 1
    let h ← mkAppM ``most_or #[a, b, h, h', fits]
    return some (l, ← mkExpectedTypeHint h (← mkLe (← mkAppM ``BitVec.toNat #[x]) (mkNatLit l)))
  | (``HMod.hMod, #[_, _, _, _, a, c]) =>
    let some ⟨_, v⟩ ← getBitVecValue? c | return ← any
    if v.toNat == 0 then return ← any
    let n := mkNatLit (v.toNat - 1)
    let same ← mkEqRefl (← mkAppM ``BitVec.toNat #[c])
    let h ← mkExpectedTypeHint same (← mkEq (← mkAppM ``BitVec.toNat #[c]) (mkNatAdd n (mkNatLit 1)))
    return some (v.toNat - 1, ← mkAppM ``most_mod #[a, h])
  | (``HShiftRight.hShiftRight, #[_, _, _, _, a, k]) =>
    let some n ← getNatValue? k | return ← any
    if n > 64 then return ← any
    let some (m, h) ← most a | return none
    let l := m / 2 ^ n
    return some (l, ← mkExpectedTypeHint (← mkAppM ``most_right #[a, k, h]) (← mkLe (← mkAppM ``BitVec.toNat #[x]) (mkNatLit l)))
  | (``HShiftLeft.hShiftLeft, #[_, _, _, _, a, k]) =>
    let some n ← getNatValue? k | return ← any
    if n > 64 then return ← any
    let some (m, h) ← most a | return none
    let l := m * 2 ^ n
    if l ≥ 2 ^ w then return ← any
    return some (l, ← mkExpectedTypeHint (← mkAppM ``most_left #[a, k, h]) (← mkLe (← mkAppM ``BitVec.toNat #[x]) (mkNatLit l)))
  | (``BitVec.ofNat, #[_, n]) =>
    if n.isAppOfArity ``BitVec.toNat 2 then
      let some (m, h) ← most n.appArg! | return ← any
      if m < 2 ^ w then return some (m, ← mkAppM ``most_of #[mkNatLit w, h])
    any
  | _ => any

/-- An index that a mask or a shift keeps small, as in `digits[b&31]`. -/
simproc_decl maskedWord (BitVec.toInt (BitVec.ofNat _ (BitVec.toNat _))) := fun e => do
  let #[w, x] := e.appArg!.getAppArgs | return .continue
  let some n ← Nat.fromExpr? w | return .continue
  let some (m, h) ← most x.appArg! | return .continue
  if n == 0 || m ≥ 2 ^ (n - 1) then return .continue
  let fits ← mkDecideProof (mkAnd (← mkLt (mkNatLit 0) (mkNatLit n)) (← mkLt (mkNatLit m) (mkNatPow (mkNatLit 2) (mkNatSub (mkNatLit n) (mkNatLit 1)))))
  let h ← mkAppM ``word_most #[mkNatLit n, h, fits]
  let some (_, _, new) := (← inferType h).eq? | return .continue
  return .visit { expr := new, proof? := some h }

simproc_decl maskedBelow ((Nat.cast (BitVec.toNat _) : Int) < _) := fun e => do
  let #[_, _, a, b] := e.getAppArgs | return .continue
  let some b' ← Int.fromExpr? b | return .continue
  let some (m, h) ← most a.appArg!.appArg! | return .continue
  if b' ≤ m then return .continue
  let fits ← mkDecideProof (← mkLt (mkNatLit m) (mkNatLit b'.toNat))
  let h ← mkAppM ``cast_below #[h, fits]
  return .done { expr := mkConst ``True, proof? := some (← mkExpectedTypeHint h (← mkEq e (mkConst ``True))) }

simproc_decl natBelow (BitVec.toNat _ < _) := fun e => do
  let #[_, _, a, b] := e.getAppArgs | return .continue
  let some b' ← Nat.fromExpr? b | return .continue
  let some (m, h) ← most a.appArg! | return .continue
  if b' ≤ m then return .continue
  let h ← mkAppM ``Nat.lt_of_le_of_lt #[h, ← mkDecideProof (← mkLt (mkNatLit m) b)]
  return .done { expr := mkConst ``True, proof? := some (← mkEqTrue h) }

/-- What an array holds after a write to an element that the inputs choose. -/
theorem look_set {α : Type} {n : Nat} (v : Vector α n) (i j : Nat) (x d : α) :
    (v.setIfInBounds i x)[j]?.getD d = if i = j then (if i < n then x else d) else v[j]?.getD d := by
  rw [Vector.getElem?_setIfInBounds]
  repeat' split
  all_goals simp_all

theorem look_replicate {α : Type} (n i : Nat) (x : α) : (Vector.replicate n x)[i]?.getD x = x := by
  rw [Vector.getElem?_replicate]
  split <;> rfl

theorem look_other {α : Type} [DecidableEq α] (xs : List α) (i : Nat) (d c : α)
    (h : (decide (d ≠ c) && xs.all fun x => decide (x ≠ c)) = true) : xs[i]?.getD d ≠ c := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  cases e : xs[i]? with
  | none => exact h.1
  | some x => exact h.2 x (List.mem_of_getElem? e)
theorem absent_cons {α : Type} {c a : α} {xs : List α} (h : a ≠ c) (h' : c ∉ xs) : c ∉ a :: xs := by
  simp only [List.mem_cons, not_or]; exact ⟨Ne.symm h, h'⟩
theorem absent_append {α : Type} {c : α} {xs ys : List α} (h : c ∉ xs) (h' : c ∉ ys) : c ∉ xs ++ ys := by
  simp only [List.mem_append, not_or]; exact ⟨h, h'⟩
theorem absent_set {α : Type} {c a : α} {xs : List α} (i : Nat) (h : c ∉ xs) (h' : a ≠ c) : c ∉ xs.set i a := by
  intro m
  rcases List.mem_or_eq_of_mem_set m with m | m
  · exact h m
  · exact h' m.symm

/-- Prove that `x` is not the constant `c`: another constant, or an entry of a
constant table that has no `c`. -/
def other? (x c : Expr) : MetaM (Option Expr) := do
  let p := mkApp3 (mkConst ``Ne [1]) (← inferType c) x c
  let decided (p : Expr) : MetaM (Option Expr) := do
    let d ← mkDecide p
    if (← withAtLeastTransparency .default (whnf d)).isConstOf ``true then return some (← mkDecideProof p)
    return none
  if x.isAppOfArity ``Option.getD 3 && (x.getArg! 1).isAppOfArity ``GetElem?.getElem? 7 then
    let look := (x.getArg! 1).getAppArgs
    if look[5]!.hasFVar || look[5]!.hasMVar || x.appArg!.hasFVar || !look[0]!.isAppOf ``List then return none
    let h ← mkAppM ``look_other #[look[5]!, look[6]!, x.appArg!, c]
    let .forallE _ q _ _ ← inferType h | return none
    let some (_, l, _) := q.eq? | return none
    unless (← withAtLeastTransparency .default (whnf l)).isConstOf ``true do return none
    return some (mkApp h (← mkExpectedTypeHint (← mkEqRefl (mkConst ``true)) q))
  if x.hasFVar || x.hasMVar then return none
  decided p

/-- Prove that the constant `c` is not in `xs`. -/
partial def absent? (c xs : Expr) : MetaM (Option Expr) := do
  match xs.getAppFnArgs with
  | (``List.nil, #[t]) => return some (← mkAppOptM ``List.not_mem_nil #[t, c])
  | (``List.cons, #[_, a, xs]) =>
    let some h ← other? a c | return none
    let some h' ← absent? c xs | return none
    return some (← mkAppM ``absent_cons #[h, h'])
  | (``HAppend.hAppend, #[_, _, _, _, xs, ys]) =>
    let some h ← absent? c xs | return none
    let some h' ← absent? c ys | return none
    return some (← mkAppM ``absent_append #[h, h'])
  | (``List.set, #[_, xs, i, a]) =>
    let some h' ← other? a c | return none
    let some h ← absent? c xs | return none
    return some (← mkAppM ``absent_set #[i, h, h'])
  | _ => return none

/-- A byte that a text cannot have, because no table that the code reads has it. -/
simproc_decl absentByte (_ ∈ (_ : List (BitVec _))) := fun e => do
  let #[_, _, _, xs, c] := e.getAppArgs | return .continue
  if c.hasFVar || c.hasMVar then return .continue
  let some h ← absent? c xs | return .continue
  return .done { expr := mkConst ``False, proof? := some (← mkEqFalse h) }

/-- An entry of a table is not a byte that the table does not have. -/
simproc_decl otherByte ((_ : BitVec _) = _) := fun e => do
  let #[_, x, c] := e.getAppArgs | return .continue
  unless x.isAppOfArity ``Option.getD 3 && !c.hasFVar && !c.hasMVar do return .continue
  let some h ← other? x c | return .continue
  return .done { expr := mkConst ``False, proof? := some (← mkEqFalse h) }

/-- The place of a byte in a list with one more element in front. -/
def later (i : Int) : Int := if i = -1 then -1 else i + 1
theorem later_none : later (-1) = -1 := rfl
theorem later_some {i : Int} (h : 0 ≤ i) : later i = i + 1 := by
  unfold later; split <;> omega

theorem take_whole {α : Type} (xs ys : List α) {n m : Nat} (h : xs.length = m) (h' : n = m) : (xs ++ ys).take n = xs := by
  subst h' h; exact List.take_left

/-- The start of a joined text, as in `strings.HasPrefix(kind+"/"+id, kind+"/")`. -/
simproc_decl takeWhole (List.take _ (_ ++ _)) := fun e => do
  let #[_, n, both] := e.getAppArgs | return .continue
  let (xs, ys) := (both.appFn!.appArg!, both.appArg!)
  let size ← Simp.simp (← mkAppM ``List.length #[xs])
  let some h ← number? (← mkEq n size.expr) | return .continue
  return .visit { expr := xs, proof? := some (← mkAppM ``take_whole #[xs, ys, ← size.getProof, h]) }
/-- Close the goal with two hypotheses `p` and `¬ p`. Unlike `contradiction`, this
does not compute anything, which can reach a limit for a large constant. -/
elab "opposites" : tactic => withMainContext do
  let facts ← (← getLCtx).decls.toArray.reduceOption.filterMapM fun d => do
    if d.isImplementationDetail then return none
    return some (d.toExpr, ← instantiateMVars d.type)
  for (h, t) in facts do
    if let some p := t.not? then
      if let some (h', _) := facts.find? (·.2 == p) then
        return ← (← getMainGoal).assign (← mkFalseElim (← getMainTarget) (mkApp h h'))
  throwError "no opposites"

theorem take_part {α : Type} (xs ys : List α) {n m k : Nat} (h : xs.length = m) (h' : n = m + k) :
    (xs ++ ys).take n = xs ++ ys.take k := by
  subst h' h; simp [List.take_append, List.take_of_length_le]
theorem drop_part {α : Type} (xs ys : List α) {n m k : Nat} (h : xs.length = m) (h' : n = m + k) :
    (xs ++ ys).drop n = ys.drop k := by
  subst h' h; simp [List.drop_append]
theorem take_every {α : Type} (xs : List α) {n m : Nat} (h : xs.length = m) (h' : m ≤ n) : xs.take n = xs :=
  List.take_of_length_le (h ▸ h')
theorem drop_every {α : Type} (xs : List α) {n m : Nat} (h : xs.length = m) (h' : m ≤ n) : xs.drop n = [] :=
  List.drop_of_length_le (h ▸ h')

/-- Cut a joined text at or shortly after the end of its first part. -/
def cutJoined (part every : Name) (e : Expr) : SimpM Simp.Step := do
  let #[_, n, xs] := e.getAppArgs | return .continue
  if xs.hasLooseBVars || n.hasLooseBVars then return .continue
  let result (h : Expr) : MetaM Simp.Step := do
    let some (_, _, new) := (← inferType h).eq? | return .continue
    return .visit { expr := new, proof? := some h }
  let sizeOf (xs : Expr) : SimpM Simp.Result := do Simp.simp (← mkAppM ``List.length #[xs])
  let all ← sizeOf xs
  if let some h ← number? (← mkLe all.expr n) then return ← result (← mkAppM every #[xs, ← all.getProof, h])
  unless xs.isAppOfArity ``HAppend.hAppend 6 do return .continue
  let size ← sizeOf xs.appFn!.appArg!
  for k in [0, 1, 2, 3, 4] do
    if let some h ← number? (← mkEq n (mkNatAdd size.expr (mkNatLit k))) then
      return ← result (← mkAppOptM part #[none, xs.appFn!.appArg!, xs.appArg!, none, none, mkNatLit k, ← size.getProof, h])
  return .continue
simproc_decl takeJoined (List.take _ _) := cutJoined ``take_part ``take_every
simproc_decl dropJoined (List.drop _ _) := cutJoined ``drop_part ``drop_every

theorem text_cases (c : BitVec 8) (xs : List (BitVec 8)) : c ∉ xs ∨ ∃ a b, xs = a ++ c :: b ∧ c ∉ a := by
  by_cases h : c ∈ xs
  · exact .inr (List.eq_append_cons_of_mem h)
  · exact .inl h

/- strings.Index compares a text with the one that it looks for first. -/
theorem self_here (a b : List (BitVec 8)) (c : BitVec 8) :
    (if [c] = a ++ c :: b then (0 : Int) else (a.length : Int)) = a.length := by
  split
  · rename_i h
    cases a with
    | nil => rfl
    | cons x a => simp at h
  · rfl
theorem self_absent {a : List (BitVec 8)} {c : BitVec 8} (h : c ∉ a) : ([c] = a) = False := by
  simp only [eq_iff_iff, iff_false]; intro e; subst e; simp at h

theorem empty_text (a : List (BitVec 8)) : ((a.length : Int) ≤ 0) = (a = []) := by
  simp only [eq_iff_iff]; rw [← List.length_eq_zero_iff]; omega

/-- The inputs in a joined text. -/
partial def inputTexts (t : Expr) : Array Expr :=
  if t.isAppOfArity ``HAppend.hAppend 6 then inputTexts t.appFn!.appArg! ++ inputTexts t.appArg!
  else if t.isAppOfArity ``List.cons 3 then inputTexts t.appArg!
  else if t.isFVar then #[t] else #[]

/-- An input text of which it is unknown whether it has the byte that the code looks for. -/
def unknownText (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let facts := (← (← getLCtx).decls.toArray.reduceOption.filterM fun d =>
    if d.isImplementationDetail then return false else isProp d.type)
  let facts ← facts.mapM fun d => instantiateMVars d.type
  for look in e.collectOuter (fun e => e.isAppOfArity `Vergo.indexByte 2 && !e.hasLooseBVars) do
    let c := look.appArg!
    if c.hasFVar then continue
    for x in inputTexts look.appFn!.appArg! do
      let known := facts.any fun p => match p.not? with
        | some q => q.isAppOfArity ``Membership.mem 5 && q.getAppArgs[3]! == x && q.getAppArgs[4]! == c
        | none => false
      unless known do return some (x, c)
  return none

/-- Settles what the last step of the code returns. -/
syntax "last_step" : tactic

/-- What evaluates the values between the steps. -/
structure Rules where
  ctx : Simp.Context
  procs : Simp.SimprocsArray
  /-- The functions that the steps go through. -/
  code : NameSet
  /-- Give up on a goal that is larger than this when written out. Code that keeps
  a struct in a loop can double it with every pass. -/
  largest : Option Nat := none
  /-- Look at where an input text has a byte that the code looks for. -/
  texts : Bool := false
  /-- Use what url.Parse returns instead of its code, see parsed?. -/
  schemes : Bool := false

def factsOf : MetaM (Array LocalDecl) := do
  (← getLCtx).decls.toArray.reduceOption.filterM fun d =>
    if d.isImplementationDetail then return false else isProp d.type

/-- Evaluate `e` as far as the hypotheses allow. -/
def Rules.eval (r : Rules) (e : Expr) : MetaM Simp.Result := do
  let mut theorems := r.ctx.simpTheorems
  for d in ← factsOf do
    -- As a rule for simp, n = n + k - 1 would never end.
    if let some (_, a, b) := (← instantiateMVars d.type).eq? then
      if (b.find? (· == a)).isSome then continue
    theorems ← theorems.addTheorem (.fvar d.fvarId) d.toExpr
  return (← simp e (← (r.ctx.setSimpTheorems theorems).setLctxInitIndices) r.procs).1

def isTruth (e : Expr) : Option Bool :=
  if e.isConstOf ``True then some true else if e.isConstOf ``False then some false else none

def prove? (p : Expr) : TacticM (Option Expr) := do
  let saved ← saveState
  let g ← mkFreshExprSyntheticOpaqueMVar p
  try
    let left ← Tactic.run g.mvarId! (evalTactic (← `(tactic| omega)))
    if left.isEmpty then return some (← instantiateMVars g)
  catch _ => pure ()
  saved.restore
  return none

/-- A condition's value and the proof that it or its negation holds, if known. -/
def Rules.decide? (r : Rules) (c : Expr) : TacticM (Except Expr (Expr × Bool)) := do
  let v ← r.eval c
  match isTruth v.expr with
  | some true => return .ok (← mkOfEqTrue (← v.getProof), true)
  | some false => return .ok (← mkOfEqFalse (← v.getProof), false)
  | none => pure ()
  if ← comparesNumbers v.expr then
    let back (p : Expr) (yes : Bool) : MetaM Expr := do
      let same ← v.getProof
      if yes then mkEqMPR same p else mkEqMPR (← mkCongrArg (mkConst ``Not) same) p
    if let some p ← prove? (mkNot v.expr) then return .ok (← back p false, false)
    if let some p ← prove? v.expr then return .ok (← back p true, true)
  return .error v.expr

/-- Go through the conditions in `a` whose value is known, until `b` is left. -/
partial def Rules.leadsTo (r : Rules) (a b : Expr) : TacticM (Option Expr) := do
  if a == b then return some (← mkEqRefl a)
  unless a.isAppOfArity ``ite 5 do return none
  let .ok (h, yes) ← r.decide? (a.getArg! 1) | return none
  let next ← choose a h yes
  let some rest ← r.leadsTo next.expr b | return none
  return some (← mkEqTrans next.proof?.get! rest)

/-- Both branches of `ite c a b` go on in the same way, although `a` has another
condition first, as in `if limit > 0 && used >= limit`. -/
def Rules.join? (r : Rules) (e : Expr) : TacticM (Option Simp.Result) := do
  let #[α, c, d, a, b] := e.getAppArgs | return none
  for yes in [true, false] do
    let (long, short) := if yes then (a, b) else (b, a)
    unless long.isAppOfArity ``ite 5 && (long.find? (· == short)).isSome do continue
    let p := if yes then c else mkNot c
    let v ← r.eval p
    let proof ← withLocalDeclD `h p fun h => do
      withLocalDeclD `h' v.expr fun h' => do
        let some same ← r.leadsTo long short | return none
        let same := (← instantiateMVars same).replaceFVar h' (← mkEqMP (← v.getProof) h)
        return some (← mkLambdaFVars #[h] same)
    if let some h := proof then
      let u := e.getAppFn.constLevels!
      return some { expr := short, proof? := some (mkAppN (mkConst (if yes then ``skip_yes else ``skip_no) u) #[α, c, d, a, b, h]) }
  return none

/-- Whether a function with a result of this type is code that can panic or loop. -/
def isOutcome (type : Expr) : Bool := match type.getAppFn.constName? with
  | some n => n == `Vergo.Outcome || n == `Vergo.Run || n.getString! == "Step"
  | none => false

/-- The part of `e` that runs first, what waits for its result, and where that is
in `e`. -/
structure Focus where
  first : Expr
  waiting : Option Expr := none
  fill : Expr → Expr := id
  around : Expr → Expr := id

partial def focus (e : Expr) : MetaM Focus := do
  let some name := e.getAppFn.constName? | return { first := e }
  let last := name.getString!
  let args := e.getAppArgs
  let place ← if let some info ← getMatcherInfo? name then
      pure (if info.numDiscrs == 1 && args.size > info.numParams + 1 then some (info.numParams + 1) else none)
    else if name == `Vergo.Outcome.bind || name == `Vergo.Outcome.bindOr || name == `Vergo.Run.bind then
      args.findIdxM? fun a => return !(← isType a)
    else if last.startsWith "ran" && (last.drop 3).isNat then pure (some (args.size - 1))
    else pure none
  let some i := place | return { first := e }
  let inside ← focus args[i]!
  let put (x : Expr) := mkAppN e.getAppFn (args.set! i x)
  return { first := inside.first, waiting := inside.waiting <|> some e, fill := put ∘ inside.fill
           around := if inside.waiting.isSome then put ∘ inside.around else id }

inductive Next where
  | go (g : MVarId)
  | split (g : MVarId) (c : Expr)
  | finish (g : MVarId)
  /-- Look at where the input text `x` has the byte `c` first. -/
  | search (g : MVarId) (x c : Expr)

/-- The body of a function for these arguments. That of a loop is one pass. -/
def unfoldOnce (e : Expr) : MetaM (Option Simp.Result) := do
  let some name := e.getAppFn.constName? | return none
  if name.getString! == "run" then
    for eqn in (← getEqnsFor? name).getD #[] do
      let h ← mkConstWithFreshMVarLevels eqn
      let (xs, _, type) ← forallMetaTelescope (← inferType h)
      let some (_, l, r) := type.eq? | continue
      if ← isDefEq l e then
        return some { expr := (← instantiateMVars r).headBeta, proof? := ← mkExpectedTypeHint (← instantiateMVars (mkAppN h xs)) (← mkEq e (← instantiateMVars r)) }
    return none
  let some body ← delta? e | return none
  return some { expr := body.headBeta }

/-- What url.Parse returns for the text in this call, if the text starts with a known
scheme or if nothing is known about it. The theorems `starts` and `written` are in
rule_address_schemes.lean and rule_address_links.lean. -/
def parsed? (e : Expr) : TacticM (Option Simp.Result) := do
  let (.const name _, #[text, fuel]) := (e.getAppFn, e.getAppArgs) | return none
  let ns := name.getPrefix
  unless name.getString! == "implementation" && (← getEnv).contains (ns ++ `starts) do return none
  let small (p : Expr) : TacticM Expr := do
    let g ← mkFreshExprSyntheticOpaqueMVar p
    unless (← Tactic.run g.mvarId! (evalTactic (← `(tactic| (
      (try simp only [List.length_append, List.length_cons, List.length_nil])
      omega))))).isEmpty do throwError "a long text"
    instantiateMVars g
  let apply (h : Expr) : TacticM (Option Simp.Result) := do
    let (xs, _, _) ← forallMetaTelescope (← inferType h)
    let h := mkAppN h xs
    for x in xs do
      let p ← instantiateMVars (← inferType x)
      if (← inferType p).isProp then x.mvarId!.assign (← small p)
    let some (_, _, r) := (← instantiateMVars (← inferType h)).eq? | return none
    return some { expr := r, proof? := ← mkExpectedTypeHint (← instantiateMVars h) (← mkEq e r) }
  let mut letters := #[]
  let mut rest := text
  repeat
    let (``List.cons, #[_, c, t]) := rest.getAppFnArgs | break
    let some ⟨_, b⟩ ← getBitVecValue? c | break
    rest := t
    if b.toNat == 58 then
      if letters.isEmpty then break
      let word := letters.map (·.2)
      let type ← inferType c
      let other := if word == #[104, 116, 116, 112] || word == #[104, 116, 116, 112, 115] then #[104, 116, 116, 112] else #[97]
      let v ← mkListLit type (← other.toList.mapM fun (n : Nat) => mkNumeral type n)
      let w ← mkListLit type (letters.toList.map (·.1))
      let mut h := mkApp2 (mkConst (ns ++ `starts)) v w
      for _ in [0:4] do h := mkApp h (← mkDecideProof (← whnfR (← inferType h)).bindingDomain!)
      return ← apply (mkApp2 h rest fuel)
    unless 97 ≤ b.toNat && b.toNat ≤ 122 do break
    letters := letters.push (c, b.toNat)
  let h ← mkConstWithFreshMVarLevels (ns ++ `written)
  let size ← small (← whnfR (← inferType (mkApp h text))).bindingDomain!
  apply (mkApp3 h text size fuel)

/-- One step of the code on the left of the goal. -/
def Rules.step (r : Rules) (g : MVarId) : TacticM Next := g.withContext do
  let target ← instantiateMVars (← g.getType)
  let some (type, lhs, rhs) := target.eq? | return .finish g
  let at_ ← focus lhs
  let x := at_.first
  let replace (new : Simp.Result) : MetaM MVarId := do
    let to ← mkEq (at_.fill new.expr) rhs
    match new.proof? with
    | none => g.replaceTargetDefEq to
    | some h =>
      let f := mkLambda `x .default (← inferType x) (mkApp3 target.getAppFn type (at_.fill (.bvar 0)) rhs)
      g.replaceTargetEq to (← mkExpectedTypeHint (← mkCongrArg f h) (← mkEq target to))
  if x.isAppOfArity ``ite 5 then
    match ← r.decide? (x.getArg! 1) with
    | .ok (h, yes) => return .go (← replace (← choose x h yes))
    | .error c =>
      if r.texts then
        if let some (t, b) ← unknownText c then return .search g t b
      if let some new ← r.join? x then return .go (← replace new)
      let some inner := (firstIf? c).map (·.getArg! 1) | return .split g c
      -- A condition inside of the condition can be known.
      let .ok (h, yes) ← r.decide? inner | return .split g inner
      let (_, g) ← (← g.assert `h (if yes then inner else mkNot inner) h).intro1
      return .go g
  let some name := x.getAppFn.constName? | return .finish g
  let own ← inferType x
  let arguments : MetaM Simp.Result := do
    -- Go computes the arguments before it calls a function.
    let mut new : Simp.Result := { expr := x.getAppFn }
    for a in x.getAppArgs do new ← Simp.mkCongr new (← if ← isType a then pure { expr := a } else r.eval a)
    return new
  if isOutcome own && (← getEnv).isConstructor name then
    let new ← arguments
    if x == lhs then
      if name.getString! != "done" then
        if let some h ← prove? (mkConst ``False) then
          g.assign (← mkFalseElim target h)
          return .go (← mkFreshExprMVar (mkConst ``True)).mvarId!
        throwError "does not return"
      return .finish (← replace new)
    if new.expr != x then return .go (← replace new)
    let some waiting := at_.waiting | return .finish g
    let body ← if (← getMatcherInfo? waiting.getAppFn.constName!).isSome then pure waiting else pure ((← delta? waiting).getD waiting).headBeta
    return .go (← g.replaceTargetDefEq (← mkEq (at_.around (← whnfCore body)) rhs))
  if r.code.contains name || isOutcome own then
    let new ← arguments
    if r.schemes then
      if let some body ← parsed? new.expr then return .go (← replace (← new.mkEqTrans body))
    let some body ← unfoldOnce new.expr | return .finish g
    return .go (← replace (← new.mkEqTrans body))
  if type.isConstOf ``Bool && x == lhs then
    let v ← r.eval x
    if v.expr.isAppOfArity ``ite 5 && v.expr != x then return .go (← replace v)
    return .finish (← replace v)
  return .finish g

theorem some_text {α : Type} {xs : List α} (h : ¬ xs = []) : 0 < (xs.length : Int) := by
  have := mt List.length_eq_zero_iff.mp h; omega

/-- Use the case `h : c` or `h : ¬ c` in the rest of the goal. Two unknown values
that are equal become one, and two that are not can be compared in any order. -/
def knownCase (g : MVarId) (texts := false) : TacticM (List MVarId) := g.withContext do
  let some d := (← getLCtx).lastDecl | return [g]
  let p ← instantiateMVars d.type
  if ← comparesNumbers p then
    if let some h ← prove? (mkConst ``False) then
      g.assign (← mkFalseElim (← g.getType) h)
      return []
  if let some (_, a, b) := p.eq? then
    if a.isFVar || b.isFVar then
      if let some g ← observing? (subst g d.fvarId) then return [g]
  if let some (_, a, b) := p.not?.bind (·.eq?) then
    if texts && b.isAppOfArity ``List.nil 1 && a.isFVar then
      let size ← mkAppM ``some_text #[d.toExpr]
      let (_, g) ← (← g.assert `h (← inferType size) size).intro1
      return ← g.withContext do
        let some h ← prove? (mkConst ``False) | return [g]
        g.assign (← mkFalseElim (← g.getType) h)
        return []
    let (_, g) ← (← g.assert `h (mkNot (← mkEq b a)) (← mkAppM ``Ne.symm #[d.toExpr])).intro1
    return [g]
  return [g]

partial def Rules.run (r : Rules) (g : MVarId) (steps : Nat) : TacticM (List MVarId) := do
  if steps == 0 then throwError "too many steps"
  if (← g.getType).isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return []
  checkSystem "steps"
  if let some n := r.largest then
    if (← instantiateMVars (← g.getType)).sizeWithoutSharing > n then throwError "the goal is too large"
  let next ← match ← r.step g with
    | .finish g => g.withContext do
      if r.texts then
        if let some (x, c) ← unknownText (← instantiateMVars (← g.getType)) then return .search g x c
      return .finish g
    | next => pure next
  match next with
  | .search g x c =>
    setGoals [g]
    let (x, c) ← g.withContext do return (← Term.exprToSyntax x, ← Term.exprToSyntax c)
    evalTactic (← `(tactic| (
      rcases text_cases $c $x with h | ⟨a, b, same, h⟩
      rotate_left
      (subst same; try simp only [List.length_append, List.length_cons] at *))))
    let mut left := []
    for g in ← getGoals do left := left ++ (← r.run g (steps - 1))
    return left
  | .go g => r.run g (steps - 1)
  | .split g c =>
    setGoals [g]
    let c ← g.withContext <| Term.exprToSyntax (if r.texts then c.not?.getD c else c)
    evalTactic (← `(tactic| by_cases h : $c))
    let mut left := []
    for g in ← getGoals do
      for g in ← knownCase g r.texts do left := left ++ (← r.run g (steps - 1))
    return left
  | .finish g =>
    setGoals [g]
    evalTactic (← `(tactic| last_step))
    getGoals
def lemmasOf (call : TSyntax `tactic) : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) :=
  match call with
  | `(tactic| simp only [$lemmas,*]) => lemmas.getElems.map (⟨·.raw⟩)
  | _ => #[]

/-- The code that the steps go through, the lemmas for values, and those for bytes. -/
def prepare (lemmas : Array Syntax) : TacticM (NameSet × Array (TSyntax ``Lean.Parser.Tactic.simpLemma) × Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) := do
  let env ← getEnv
  let mut code : NameSet := {}
  let mut values : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[]
  for l in lemmas do
    let steps ← match (⟨l⟩ : TSyntax ``Lean.Parser.Tactic.simpLemma) with
      | `(Lean.Parser.Tactic.simpLemma| $x:ident) => do
        let some n ← observing? (realizeGlobalConstNoOverload x) | pure none
        let some (.defnInfo info) := env.find? n | pure none
        let out ← forallTelescope info.type fun _ t => return t
        pure (if isOutcome out then some n else none)
      | _ => pure none
    match steps with
    | some n => code := code.insert n
    | none => values := values.push ⟨l⟩
  values := values ++ lemmasOf (← `(tactic| simp only [
    has_cons', has_filter', has_nil', get_cons, get_union, get_filter, get_nil, eq_self, ↓reduceIte, ne_eq,
    not_true_eq_false, not_false_eq_true, decide_true, decide_false, decide_eq_true_eq, Bool.not_true,
    Bool.not_false, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true, Bool.or_eq_true,
    Bool.true_eq_false, Bool.false_eq_true, reduceCtorEq, Option.isSome_some, Option.isSome_none,
    Option.getD_some, Option.getD_none, ite_self, true_and, and_true, false_and, and_false, true_or, or_true,
    false_or, or_false, and_self, or_self, gt_iff_lt, ge_iff_le, Int.reduceAdd, Int.reduceSub, Int.reduceMul,
    Int.reduceNeg, Int.reduceLT, Int.reduceLE, Int.reduceEq, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul,
    Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reducePow, Nat.reduceMod, Int.reduceToNat,
    Int.cast_ofNat_Int, BitVec.reduceOfInt, BitVec.reduceToInt, BitVec.reduceOfNat, BitVec.reduceEq,
    Int.zero_add, Int.add_zero]))
  -- Facts about lists of bytes and their lengths, for code that takes messages
  -- apart. Omega decides many small questions there, which takes long if the steps
  -- lead nowhere, so that attempt has far fewer steps.
  let aboutBytes := lemmasOf (← `(tactic| simp only [
    List.cons.injEq, absentByte, takeWhole, maskedWord, maskedBelow, natBelow, look_set, look_replicate, cast_positive, knownIf, wordInt, smaller, larger, natInt, List.cons_append, BitVec.reduceToNat, BitVec.reduceShiftLeft,
    BitVec.zero_shiftLeft, BitVec.or_zero, BitVec.zero_or, Nat.min_self, cast_min', cast_sub',
    List.length_replicate, List.length_nil, List.length_cons, List.length_append, List.length_take,
    List.length_drop, List.length_set, bytes2, bytes4, bytes8, List.take_succ_cons, List.drop_succ_cons,
    List.take_zero, List.set_cons_zero, List.set_cons_succ, List.drop_zero, List.take_nil, List.drop_nil,
    List.nil_append, List.append_nil, List.getElem?_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.length_eq_zero_iff, List.isEmpty_iff, Int.toNat_zero, Int.toNat_natCast, Int.natCast_add,
    Int.natCast_zero, Int.sub_zero, Nat.sub_zero, List.getElem?_take, List.getElem?_drop, List.getElem?_set, List.getElem?_append, List.reduceReplicate]))
  return (code, values, aboutBytes)

/-- A field of a struct that is written out. -/
def reduceProjection? (e : Expr) : MetaM (Option Expr) := do
  let some name := e.getAppFn.constName? | return none
  let some info ← getProjectionFnInfo? name | return none
  unless e.getAppNumArgs = info.numParams + 1 do return none
  let made := e.appArg!
  let some made' := (← getEnv).find? (made.getAppFn.constName?.getD .anonymous) | return none
  unless made' matches .ctorInfo _ do return none
  return made.getAppArgs[info.numParams + info.i]?

/-- Give the fields of struct inputs names of their own. -/
partial def openInputs (g : MVarId) : TacticM MVarId := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some name := (← instantiateMVars d.type).getAppFn.constName? | continue
    if (`GoRecords).isPrefixOf name && isStructure (← getEnv) name then
      let #[one] ← g.cases d.fvarId | return g
      let mut g := one.mvarId
      -- What is known about a field is said with its new name.
      for d in ← g.withContext (return (← getLCtx).getFVarIds) do
        let type ← g.withContext d.getType
        let new ← g.withContext <| Core.transform (← instantiateMVars type) (post := fun e => do
          return .done ((← reduceProjection? e).getD e))
        if new != type then g ← g.replaceLocalDeclDefEq d new
      return ← openInputs g
  return g

/-- Try `search` with these lemmas. If it fails, nothing changes. -/
def attempt (code : NameSet) (lemmas : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) (limit : Nat) (largest : Option Nat := none)
    (search : Rules → MVarId → TacticM (List MVarId) := fun r g => do r.run (← if r.texts then openInputs g else pure g) 4000)
    (texts := false) : TacticM Unit := do
  let { ctx, simprocs, .. } ← mkSimpContext (← `(tactic| simp only [$lemmas,*])) (eraseLocal := false)
  let g ← getMainGoal
  let saved ← saveState
  let used ← IO.getNumHeartbeats
  -- Lean checks the lemmas that tactics add in the background. If it refused one
  -- there after this attempt has failed, the whole proof would fail.
  try
    withOptions (Elab.async.set · false) <| withCurrHeartbeats <| tryCatchRuntimeEx
      (withTheReader Core.Context ({ · with maxHeartbeats := limit * 1000 }) do
        setGoals (← search { ctx, procs := simprocs, code, largest, texts } g))
      (fun _ => throwError "no proof")
    Tactic.done
  catch e =>
    saved.restore
    -- The next attempts have as many steps as without this one.
    IO.setNumHeartbeats used
    throw e

/-- Run the rule with these definitions, and prove it. With `long`, the attempt
that knows about bytes gets more steps. -/
elab "run_steps " long:(&"long ")? "[" lemmas:Lean.Parser.Tactic.simpLemma,* "]" : tactic => withMainContext <| Tactic.withoutRecover do
  let (code, values, aboutBytes) ← prepare lemmas.getElems
  let loops := (← getMainTarget).isAppOf ``Exists
  if loops then
    -- More passes than a loop with a constant limit usually has.
    evalTactic (← `(tactic| refine ⟨12, ?_⟩))
  -- The rule itself is a step even if it only returns a bool.
  let mut code := code
  if let some (_, lhs, _) := (← instantiateMVars (← getMainTarget)).eq? then
    if let some n := lhs.getAppFn.constName? then code := code.insert n
  let bytes := values ++ aboutBytes
  let env ← getEnv
  let large := code.any fun n => ((env.find? n).bind (·.value?)).any (·.sizeWithoutSharing > 200000)
  let texts := bytes ++ lemmasOf (← `(tactic| simp only [
    self_here, self_absent, empty_text, otherByte, later_none, later_some, takeJoined, dropJoined, List.append_assoc, List.mem_append, List.mem_cons,
    List.not_mem_nil, not_or, List.append_eq_nil_iff, List.append_cancel_left_eq, List.append_cancel_right_eq]))
  let cuts := env.contains `Vergo.indexByte
  if cuts then
    -- Where a text is cut depends on the first place of a byte in it.
    if large then return ← attempt code texts 150000 (some 4000000) (texts := true)
    -- Most rules about loops need another proof, and that one can take long.
    try return ← attempt code texts (if loops then 20000 else 100000) (some 2000000) (texts := true) catch _ => pure ()
  if large then
    -- A long function without loops, as one that writes the 26 characters of an
    -- id. Its checks all need these facts, so nothing else can work.
    attempt code bytes 150000 (some 4000000)
  else
    let limit := if long.isSome then 100000 else 20000
    try return ← attempt code values 100000 catch _ => pure ()
    if cuts || !(code.any fun n => ((env.find? n).bind (·.value?)).any fun e => (e.find? (·.isConstOf ``List.take)).isSome) then
      attempt code bytes limit (some 2000000)
    else
      try attempt code bytes limit (some 2000000) catch _ => attempt code texts 40000 (some 2000000) (texts := true)

/-- Like run_steps, for a rule in which url.Parse gets a text that starts with a known
scheme. It does not go through the other loops of the code. -/
elab "run_schemes " "[" lemmas:Lean.Parser.Tactic.simpLemma,* "]" : tactic => withMainContext <| Tactic.withoutRecover do
  let (``Exists, _) := (← instantiateMVars (← getMainTarget)).getAppFnArgs | throwError "no loop"
  -- The fuel has to be enough for texts that the rule puts together.
  let mut size := mkNatLit 0
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← whnfR (← instantiateMVars d.type)
    if t.isAppOfArity ``List 1 then size ← mkAppM ``HAdd.hAdd #[size, ← mkAppM ``List.length #[d.toExpr]]
  let enough ← Term.exprToSyntax (← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[mkNatLit 16, size], mkNatLit 100000])
  evalTactic (← `(tactic| (obtain ⟨fuel, enough⟩ : ∃ fuel, $enough ≤ fuel := ⟨_, Nat.le_refl _⟩; refine ⟨fuel, ?_⟩)))
  let (code, values, aboutBytes) ← prepare lemmas.getElems
  let mut code := code
  if let some (_, lhs, _) := (← withMainContext <| instantiateMVars (← getMainTarget)).eq? then
    if let some n := lhs.getAppFn.constName? then code := code.insert n
  let texts := values ++ aboutBytes ++ lemmasOf (← `(tactic| simp only [
    self_here, self_absent, empty_text, otherByte, later_none, later_some, takeJoined, dropJoined, List.append_assoc, List.mem_append, List.mem_cons,
    List.not_mem_nil, not_or, List.append_eq_nil_iff, List.append_cancel_left_eq, List.append_cancel_right_eq,
    List.isPrefixOf_cons₂, List.isPrefixOf_nil_left, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, beq_self_eq_true]))
  attempt code texts 150000 (some 4000000) (fun r g => do ({ r with schemes := true } : Rules).run (← openInputs g) 4000) (texts := true)

end RuleSteps
