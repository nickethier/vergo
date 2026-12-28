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

/-- No character is one of the numbers that UTF-16 uses in pairs. -/
theorem rune_gap (xs : List (BitVec 8)) (i : Int) : RuleText.runeAt xs i < 55296 ∨ 57343 < RuleText.runeAt xs i := by
  unfold RuleText.runeAt
  split
  · omega
  generalize xs.drop i.toNat = s
  simp only [RuleText.decode]
  repeat' split
  all_goals dsimp only
  all_goals omega

/-- Add where the next character of a string starts, and what is known about a
character. The model has its own copies of the functions in RuleText. -/
elab "rune_facts" : tactic => do
  let mut new := false
  let gaps := if (← allTerms).any fun e => (number? e).any fun n => n == 55296 || n == 57343 then [(`Vergo.runeAt, ``RuleText.runeAt, ``rune_gap)] else []
  for (name, copy, fact) in [(`Vergo.nextOffset, ``RuleText.nextOffset, ``next_offset), (`Vergo.runeAt, ``RuleText.runeAt, ``rune_at)] ++ gaps do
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

/-! ### How a built text starts and ends -/

/-- What a loop says about the ends of a text. The search leaves such a fact out
of all other proofs, because only `edge_rule` can use it. -/
def Edge (p : Prop) : Prop := p

def Starts {α : Type} (p l : List α) : Prop := ∃ t, l = p ++ t
def Finishes {α : Type} (p l : List α) : Prop := ∃ t, l = t ++ p

theorem Starts.more {α : Type} {p l l' : List α} (c : List α) (h : Starts p l) (e : l' = l ++ c) : Starts p l' := by
  obtain ⟨t, h⟩ := h
  exact ⟨t ++ c, by rw [e, h, List.append_assoc]⟩

theorem Starts.same {α : Type} {p l : List α} (e : l = p) : Starts p l := ⟨[], by rw [e, List.append_nil]⟩

/-- Write a joined text in one way. -/
macro "flat_text" : tactic => `(tactic| simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.append_eq])

/-- The pieces of a joined text. -/
partial def joined (e : Expr) : Array Expr :=
  if e.isAppOfArity ``HAppend.hAppend 6 then joined (e.getArg! 4) ++ joined (e.getArg! 5)
  else if e.isAppOf ``List.nil then #[] else #[e]

/-- The pieces that `e` adds to the end of `l`. -/
partial def addedPieces? (l e : Expr) : Option (Array Expr) := do
  if e == l then return #[]
  let (``HAppend.hAppend, #[_, _, _, _, l', c]) := e.getAppFnArgs | none
  return (← addedPieces? l l') ++ joined c

def join (type : Expr) (pieces : Array Expr) : MetaM Expr := do
  let some first := pieces[0]? | mkAppOptM ``List.nil #[type]
  pieces[1:].foldlM (fun x y => mkAppM ``HAppend.hAppend #[x, y]) first

/-- The length of joined pieces, as a constant and a sum of lengths. -/
def joinedSize (pieces : Array Expr) : MetaM Expr := do
  let mut constant := 0
  let mut size? := none
  for p in pieces do
    if let some (_, xs) := p.listLit? then constant := constant + xs.length
    else
      let n ← mkAppOptM ``Nat.cast #[mkConst ``Int, none, ← mkAppM ``List.length #[p]]
      size? := some (← match size? with | some m => mkAppM ``HAdd.hAdd #[m, n] | none => pure n)
  let some size := size? | return toExpr (constant : Int)
  if constant == 0 then return size
  mkAppM ``HAdd.hAdd #[size, toExpr (constant : Int)]

/-- A list that got `C` longer in each of `k` passes, and once more. -/
theorem longer {a C n m k k' : Int} (h : n = a + C * k) (e : m = n + C) (up : k' = k + 1) : m = a + C * k' := by
  subst up; rw [Int.mul_add, Int.mul_one, e, h]; omega

theorem longer_end {a C D n m k E : Int} (h : n = a + C * k) (size : m = n + D) (e : k = E ∨ (k = 0 ∧ E ≤ 0)) :
    m = a + C * E + D ∨ (m = a + D ∧ E ≤ 0) := by
  rcases e with e | ⟨e, z⟩
  · exact .inl (by rw [size, h, e])
  · exact .inr ⟨by rw [size, h, e]; omega, z⟩

/-- Work out numbers such as the first index of a loop. -/
macro "plain_numbers" : tactic => `(tactic| simp only [Int.reduceAdd, Int.reduceNeg, Int.reduceSub, BitVec.reduceOfInt, BitVec.reduceToInt,
  Int.reduceToNat, Int.toNat_natCast, List.take_length, List.drop_zero, List.nil_append, List.append_nil] at *)

theorem same_product {a b c d : Int} (x : a = c) (y : b = d) : a * b = c * d := by rw [x, y]
theorem swapped_product {a b c d : Int} (x : a = d) (y : b = c) : a * b = c * d := by rw [x, y, Int.mul_comm]

/-- Say that products of equal numbers are equal. Linear arithmetic does not see that. -/
elab "equal_products" : tactic => do
  let int := mkConst ``Int
  let mut seen : Array (Expr × Expr) := #[]
  for e in ← allTerms do
    let (``HMul.hMul, #[α, _, _, _, a, b]) := e.getAppFnArgs | continue
    if α != int || e.hasLooseBVars || (number? a).isSome || (number? b).isSome || seen.contains (a, b) then continue
    for (c, d) in seen do
      for (lemm, x, y) in [(``same_product, c, d), (``swapped_product, d, c)] do
        let some h ← linear? (mkApp3 (mkConst ``Eq [1]) int a x) | continue
        let some k ← linear? (mkApp3 (mkConst ``Eq [1]) int b y) | continue
        learn (mkAppM lemm #[h, k])
        break
    seen := seen.push (a, b)
  if seen.size < 2 then throwError "no products"

/-- Read an element of a joined text, where linear arithmetic knows in which piece it is. -/
macro "read_end" : tactic => `(tactic| (
  simp (discharger := omega) only [List.getElem?_append_right, List.getElem?_append_left]
  (try simp only [show ∀ n : Nat, ((n : Int) + 1 - 1).toNat - n = 0 from by intro n; omega, show ∀ n : Nat, ((n : Int) + 2 - 1).toNat - n = 1 from by intro n; omega,
    show ∀ n : Nat, ((n : Int) + 2 - 2).toNat - n = 0 from by intro n; omega])
  first | (simp; done) | (simp_all; done)))

/-- Look at each case of the hypothesis `h`. -/
elab "each_case " h:ident : tactic => do
  let mut (todo, done) := (← getGoals, [])
  while !todo.isEmpty do
    let g :: rest := todo | break
    let d ← g.withContext (getLocalDeclFromUserName h.getId)
    if (← g.withContext do instantiateMVars d.type).isAppOfArity ``Or 2 then
      todo := (← g.cases d.fvarId #[⟨true, [h.getId]⟩, ⟨true, [h.getId]⟩]).toList.map (·.mvarId) ++ rest
    else
      todo := rest
      done := g :: done
  setGoals done.reverse

/-- Use a fact `h` about the ends of a text, by writing the text as one piece
and the rest. -/
macro "use_edge " h:ident : tactic => `(tactic| (
  simp only [Starts, Finishes] at $h:ident
  each_case $h <;>
  (try simp only [Prod.mk.injEq] at $h:ident) <;>
  (first | (obtain ⟨t, $h⟩ := $h; subst $h) | (rcases $h:ident with ⟨$h, _⟩; subst $h) | subst $h) <;>
  (try plain_numbers) <;>
  (try simp only [List.length_append, List.length_cons, List.length_nil] at *) <;>
  (try cut_texts)))

/-- Prove a goal with one fact about the ends of a text. The second attempt is slower. -/
elab "edge_rule" : tactic => do
  let all ← withMainContext do
    return (← getLCtx).decls.toArray.reduceOption.filter fun d => !d.isImplementationDetail && d.type.isAppOfArity ``Edge 1
  if all.isEmpty then throwError "no such facts"
  -- What a rule says about the end of a text depends on its length.
  let ends := ((← getMainTarget).find? fun e => e.isAppOfArity ``BitVec.ofInt 2 && (e.find? (·.isAppOfArity ``List.length 2)).isSome).isSome
  let (last, first) := all.partition fun d => (d.type.find? (·.isConstOf ``Finishes)).isSome
  let saved ← saveState
  let quick ← `(tactic| first | done | (with_reducible rfl) | (exfalso; omega) | (plain_sizes; read_end))
  for close in [quick, ← `(tactic| first | $quick:tactic | (simp_all; done) | (simp_all; omega) | grind)] do
    for d in if ends then last ++ first else first ++ last do
      try
        let mut g ← getMainGoal
        for other in all do
          if other.fvarId != d.fvarId then g ← g.tryClear other.fvarId
        g ← (← g.assert `edge d.type.appArg! d.toExpr).tryClear d.fvarId
        replaceMainGoal [g]
        evalTactic (← `(tactic| (intro edge; use_edge edge <;> $close:tactic)))
        if (← getUnsolvedGoals).isEmpty then return
        saved.restore
      catch _ => saved.restore
  throwError "no proof from the ends"

end RuleBuilt
