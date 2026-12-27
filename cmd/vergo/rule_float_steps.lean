namespace RuleFloat
open Lean Elab Tactic Meta RuleArithmetic

/-- Split on `p` unless linear arithmetic can decide it, and go on in each case
with a proof of `p` or of its negation. -/
def splitOn (p : Expr) (go : Bool → Expr → TacticM Unit) : TacticM Unit := withMainContext do
  let no ← mkAppM ``Not #[p]
  if let some h ← linear? p then return ← go true h
  if let some h ← linear? no then return ← go false h
  let g ← getMainGoal
  let yes ← mkFreshExprSyntheticOpaqueMVar (← mkArrow p (← g.getType)) (← g.getTag)
  let other ← mkFreshExprSyntheticOpaqueMVar (← mkArrow no (← g.getType)) (← g.getTag)
  g.assign (← mkAppOptM ``Decidable.byCases #[p, none, none, yes, other])
  let mut left := []
  for (m, holds) in [(yes, true), (other, false)] do
    let (h, g) ← m.mvarId!.intro1P
    setGoals [g]
    withMainContext <| go holds (.fvar h)
    left := left ++ (← getGoals)
  setGoals left

/-- Learn the parts of a fact whose conditions hold. Conditions that linear
arithmetic cannot settle are left out, because it would have to try them all. -/
partial def learnParts (h : Expr) : TacticM Unit := withMainContext do
  let p := (← instantiateMVars (← inferType h)).consumeMData
  if p.isAppOfArity ``And 2 then
    learnParts (← mkAppM ``And.left #[h])
    learnParts (← mkAppM ``And.right #[h])
  else if p.isArrow then
    if let some k ← linear? p.bindingDomain! then learnParts (h.app k)
  else learn (pure h)

structure Width where
  name : Name
  sign : Nat
  inf : Nat
  format : Float.Format

def width? : Name → Option Width
  | .str `RuleFloat.Float64 _ => some ⟨`RuleFloat.Float64, 2 ^ 63, Float.format64.inf, Float.format64⟩
  | .str `RuleFloat.Float32 _ => some ⟨`RuleFloat.Float32, 2 ^ 31, Float.format32.inf, Float.format32⟩
  | _ => none

/-- The width, name and operands of a rounded result. -/
def result? (e : Expr) : Option (Width × String × Array Expr) := do
  let .const op@(.str _ name) _ := e.getAppFn | none
  guard (if ["add", "mul", "div"].contains name then e.getAppNumArgs == 2
    else ["truncate", "ofInt", "ofFloat32", "ofFloat64", "floor", "ceil", "trunc", "round"].contains name && e.getAppNumArgs == 1)
  return (← width? op, name, e.getAppArgs)

/-- A function that returns a whole number near its argument. -/
def nearby (name : String) : Bool := ["floor", "ceil", "trunc", "round"].contains name

/-- The width of the operands, or none for an integer. -/
def operandWidth? (w : Width) : String → Option Width
  | "ofInt" => none
  | "ofFloat32" => width? `RuleFloat.Float32.rank
  | "ofFloat64" => width? `RuleFloat.Float64.rank
  | _ => some w

/-- The number closest to `x`, or to `f x`, among the sorted `ns` that is
provably an upper bound of it, or a lower bound. -/
def closest? (upper : Bool) (f : Name) (x : Expr) (ns : Array Int) : TacticM (Option Int) := do
  let mut (lo, hi) := (0, ns.size)
  let mut best := none
  while lo < hi do
    let mid := (lo + hi) / 2
    let n := toExpr ns[mid]!
    let holds := (← linear? (← withMainContext do
      let x ← if f.isAnonymous then pure x else mkAppM f #[x]
      mkAppM ``LE.le (if upper then #[x, n] else #[n, x]))).isSome
    if holds then best := some ns[mid]!
    if holds == upper then hi := mid else lo := mid + 1
  return best

/-- State the size and rank of `x`, a constant with the bits `k`. -/
def constant (w : Width) (x : Expr) (k : Nat) : TacticM Unit := do
  for (f, v) in [(`rank, Float.rk w.format k), (`size, Int.ofNat (k % w.sign))] do
    learn do mkDecideProof (← mkEq (← mkAppM (w.name ++ f) #[x]) (toExpr v))

/-- State what is known about any number `x`. -/
def number (w : Width) (x : Expr) : TacticM Unit := withMainContext do
  if let some ⟨_, k⟩ ← getBitVecValue? x then
    constant w x k.toNat
  else
    if let (``HAdd.hAdd, #[_, _, _, _, _, a]) := x.getAppFnArgs then
      learnParts (← mkAppM (w.name ++ `neg_facts) #[a])
    if let (``HAnd.hAnd, #[_, _, _, _, a, m]) := x.getAppFnArgs then
      if m.isAppOf ``Complement.complement then
        learnParts (← mkAppM (w.name ++ `abs_facts) #[a])
    learnParts (← mkAppM (w.name ++ `size_facts) #[x])

/-- Split on the sign of `x`, which decides its size. -/
def withSign (w : Width) (x : Expr) (go : TacticM Unit) : TacticM Unit := do
  if (← withMainContext <| getBitVecValue? x).isSome then return ← go
  splitOn (← withMainContext do mkAppM ``LE.le #[toExpr (0 : Int), ← mkAppM (w.name ++ `rank) #[x]]) fun positive h => do
    learn (mkAppM (w.name ++ if positive then `size_plus else `size_minus) #[h])
    go

/-- What the search for bounds has found: the ranks of the constants to try, the
integers to try, and the bounds that are already known, of an integer or of the
rank or size of a number. -/
structure Bounds where
  constants : Array Int
  integers : Array Int
  known : List ((Name × Expr × Bool) × Option Int) := []
  done : List Expr := []

def Bounds.find (b : Bounds) (upper : Bool) (f : Name) (x : Expr) : TacticM (Option Int × Bounds) := do
  if let some n := b.known.lookup (f, x, upper) then return (n, b)
  if f.isAnonymous then
    let n ← closest? upper f x b.integers
    return (n, { b with known := ((f, x, upper), n) :: b.known })
  let size := f.getString! == "size"
  let n ← match ← withMainContext <| getBitVecValue? x, f.getPrefix with
    | some ⟨_, k⟩, _ =>
      let sign := if f.getPrefix == `RuleFloat.Float64 then 2 ^ 63 else 2 ^ 31
      pure (some (if size then Int.ofNat (k.toNat % sign) else if k.toNat < sign then k.toNat else sign - k.toNat))
    | none, _ => closest? upper f x (if size then b.constants.filter (0 ≤ ·) else b.constants)
  return (n, { b with known := ((f, x, upper), n) :: b.known })

/-- Bound a result by the same operation on constants that bound its operands,
and return the ranks of the new bounds. -/
def bounds (w : Width) (name : String) (e h : Expr) (known : Bounds) : TacticM Bounds := do
  let monotone := name == "add" || name == "ofInt" || nearby name
  let source := operandWidth? w name
  let f := match source with
    | none => .anonymous
    | some s => s.name ++ if monotone then `rank else `size
  let mut known := known
  for upper in [true, false] do
    let mut ns := #[]
    for x in e.getAppArgs do
      let (n, k) ← known.find (upper != (name == "div" && ns.size == 1)) f x
      known := k
      if let some n := n then ns := ns.push n
    if ns.size != e.getAppNumArgs then continue
    let mut (other, result) := (e.getAppFn, 0)
    if let some s := source then
      let bits := ns.map fun n => if n < 0 then s.sign + n.natAbs else n.natAbs
      let (a, b) := (bits[0]!, bits.back!)
      result := match name with
        | "add" => Float.add w.format a b
        | "mul" => Float.mul w.format a b
        | "div" => Float.div w.format a b
        | "floor" => Float.whole w.format Float.down Float.up a
        | "ceil" => Float.whole w.format Float.up Float.down a
        | "trunc" => Float.whole w.format Float.down Float.down a
        | "round" => Float.whole w.format Float.half Float.half a
        | _ => Float.convert s.format w.format a
      for n in bits do
        let x ← withMainContext do mkAppOptM ``BitVec.ofNat #[(← inferType e.appArg!).appArg!, toExpr n]
        constant s x n
        other := mkApp other x
    else
      (other, result) := (mkApp other (toExpr ns[0]!), Float.ofInt w.format ns[0]!)
    if w.inf < result % w.sign then continue
    constant w other result
    let some h' ← linear? (← withMainContext do mkAppM ``LE.le #[← mkAppM (w.name ++ `size) #[other], toExpr (Int.ofNat w.inf)]) | continue
    withMainContext do
      learnParts (← mkAppM (w.name ++ .mkSimple (name ++ "_order")) (e.getAppArgs ++ other.getAppArgs ++ #[h, h']))
    let rank := Float.rk w.format result
    known := { known with known := ((w.name ++ if monotone then `rank else `size, e, upper), some rank) :: known.known }
    for n in [rank, -rank] do
      unless known.constants.contains n do known := { known with constants := (known.constants.push n).qsort (· < ·) }
  return known

/-- Bound the results `known`, each with a proof that it is a number. The last
one comes first. -/
def boundAll (known : List (Expr × Expr)) (b : Bounds) : TacticM Bounds := do
  let mut b := b
  for (e, h) in known.reverse do
    if let some (w, name, _) := result? e then
      unless name == "truncate" || b.done.contains e do
        b ← bounds w name e h { b with done := e :: b.done }
  return b

/-- State what is known about `e`, the number `x` without its fraction. It is only
known for a finite number, by the proof `h`. -/
def whole (w : Width) (x h : Expr) (known : List (Expr × Expr)) (b : Bounds) : TacticM Unit := do
  let order (y h' : Expr) : TacticM Unit := withMainContext do
    learnParts (← mkAppM (w.name ++ `truncate_order) #[x, y, h, h'])
  for (e, _) in known do
    if e.isAppOf (w.name ++ `ofInt) then
      let v := e.appArg!
      let exact := toExpr (Int.ofNat (2 ^ (w.format.digits + 1) - 1))
      let some low ← linear? (← withMainContext do mkAppM ``LE.le #[← mkAppM ``Neg.neg #[exact], v]) | continue
      let some high ← linear? (← withMainContext do mkAppM ``LE.le #[v, exact]) | continue
      let survives ← withMainContext <| mkAppM (w.name ++ `truncate_ofInt) #[v, low, high]
      learnParts survives
      if e != x then order e (← withMainContext <| mkAppM ``And.left #[survives])
  let near := b.constants.flatMap fun n => #[n - 1, n, n + 1]
  for upper in [true, false] do
    let some n ← closest? upper (w.name ++ `rank) x (near.qsort (· < ·)) | continue
    let bits := if n < 0 then w.sign + n.natAbs else n.natAbs
    unless bits % w.sign < w.inf do continue
    let c ← withMainContext do mkAppOptM ``BitVec.ofNat #[(← inferType x).appArg!, toExpr bits]
    constant w c bits
    learn do mkDecideProof (← mkEq (← mkAppM (w.name ++ `truncate) #[c]) (toExpr (Float.truncate w.format bits)))
    let finite ← withMainContext do mkDecideProof (← mkAppM ``LT.lt #[← mkAppM (w.name ++ `size) #[c], toExpr (Int.ofNat w.inf)])
    order c finite

/-- State the facts about the results `es`, from the inside out, and finish with
linear arithmetic. `known` are the results so far that are numbers, for
comparing two results of the same operation. Finding bounds takes the most time,
so that waits until something else has failed. -/
partial def facts (es : List Expr) (known : List (Expr × Expr)) (b : Bounds) : TacticM Unit := do
  let e :: rest := es |
    if let some h ← linear? (mkConst ``False) then
      (← getMainGoal).assign h
      return ← setGoals []
    discard <| boundAll known b
    evalTactic (← `(tactic| omega))
  let some (w, name, args) := result? e | facts rest known b
  let compare (h : Expr) : TacticM Unit := do
    for (e', h') in known do
      if e'.getAppFn == e.getAppFn then
        withMainContext do
          learnParts (← mkAppM (w.name ++ .mkSimple (name ++ "_order")) (args ++ e'.getAppArgs ++ #[h, h']))
  if name == "truncate" then
    let x := args[0]!
    return ← withSign w x do
      let b ← boundAll known b
      let some h ← linear? (← withMainContext do mkAppM ``LT.lt #[← mkAppM (w.name ++ `size) #[x], toExpr (Int.ofNat w.inf)])
        | facts rest known b
      compare h
      whole w x h known b
      facts rest ((e, h) :: known) b
  let some source := operandWidth? w name | do
    let all ← withMainContext <| mkAppM (w.name ++ `ofInt_facts) args
    let h ← withMainContext <| mkAppM ``And.left #[all]
    learnParts all
    compare h
    return ← facts rest ((e, h) :: known) b
  let add := name == "add"
  (if add then id else fun go => args.foldr (withSign source) go) do
    let all ← withMainContext <| mkAppM (w.name ++ .mkSimple (name ++ "_facts")) args
    let nan ← withMainContext <| mkAppM ``And.left #[all]
    let some (isNaN, inputs) := (← withMainContext do instantiateMVars (← inferType nan)).iff? | return
    let (to, back) := (mkApp3 (mkConst ``Iff.mp) isNaN inputs nan, mkApp3 (mkConst ``Iff.mpr) isNaN inputs nan)
    let number (b : Bounds) (h : Expr) : TacticM Unit := do
      let h ← withMainContext <| mkAppM ``Int.le_of_not_gt #[h]
      withMainContext do learnParts ((← mkAppM ``And.right #[all]).app h)
      (if add then id else withSign w e) do
        compare h
        facts rest ((e, h) :: known) b
    let mut b := b
    for again in [false, true] do
      if again then b ← boundAll known b
      if let some h ← linear? (mkNot inputs) then
        let h ← withMainContext <| mkAppM ``mt #[to, h]
        learn (pure h)
        return ← number b h
      if known.all (b.done.contains ·.1) then break
    let b' := b
    splitOn isNaN fun holds h => do
      learn do if holds then return to.app h else mkAppM ``mt #[back, h]
      if holds then facts rest known b' else number b' h

/-- Whether `e` is an operation that still lacks its second operand. -/
def partialResult (e : Expr) : Bool := match e.getAppFn.constName? with
  | some (.str _ name) => ["add", "mul", "div"].contains name && e.getAppNumArgs < 2
  | _ => false

/-- Settle one case of a rule. -/
elab "float_facts" : tactic => do
  evalTactic (← `(tactic| (apply Classical.byContradiction; intro)))
  -- omega does not use that two bit vectors are different, or how an integer is
  -- calculated. The set bitvec_to_nat would also rewrite the constants in results.
  evalTactic (← `(tactic| (try simp only [and_true, true_and, decide_eq_true_eq, BitVec.toNat_eq, BitVec.le_def, BitVec.lt_def, BitVec.reduceToNat, BitVec.toNat_ofNat,
    BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_umod, BitVec.toNat_setWidth,
    BitVec.toNat_ofInt, Nat.reducePow, Nat.reduceMod] at *)))
  -- Many cases contradict themselves.
  if let some h ← linear? (mkConst ``False) then
    (← getMainGoal).assign h
    return ← setGoals []
  let terms ← allTerms
  let mut (numbers, results) := (([] : List Expr), ([] : List Expr))
  let mut constants : Array Int := #[0]
  let mut integers : Array Int := #[0, 1, 255, 65535, 2147483647, 4294967295, 9223372036854775807, 9223372036854775808, 18446744073709551615]
  for e in terms do
    if let some n := number? e then
      for n in [n - 1, n, n + 1] do
        unless integers.contains n || n.natAbs > 2 ^ 64 do integers := integers.push n
    if let some w := if partialResult e then none else e.getAppFn.constName?.bind width? then
      let result := result? e
      let isResult := result.isSome
      if isResult && !results.contains e then results := results ++ [e]
      let operands : Array (Expr × Width) := match result with
        | none => #[(e.appArg!, w)]
        | some (_, "truncate", args) => args.map ((·, w))
        | some (_, name, args) => match operandWidth? w name with
          | none => #[(e, w)]
          | some s => (args.map ((·, s))).push (e, w)
      for (x, w) in operands do
        unless numbers.contains x do
          numbers := numbers ++ [x]
          number w x
          if let some ⟨_, k⟩ ← withMainContext <| getBitVecValue? x then
            let rank := Float.rk w.format k.toNat
            for n in [rank, -rank] do unless constants.contains n do constants := constants.push n
  facts results [] { constants := constants.qsort (· < ·), integers := (integers ++ integers.map (- ·)).qsort (· < ·) }
end RuleFloat
