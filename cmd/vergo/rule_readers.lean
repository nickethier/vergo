import RuleSteps

/- Proves rules about code that reads a message piece by piece. Such code hands a
   reader, which is some bytes and a position in them, from call to call. Running
   all calls at once repeats the reader wherever the code looks at it.

   Here each function that calls others, or has a loop, gets a summary first. It
   says for any reader that the function returns, where the position is
   afterwards, and how long the results are. The caller then goes on with any
   results of which this is true. The facts come from a fixed list. The code of the
   function decides which of them stay: one that is wrong after some path is left
   out. The same is done for what stays true in a loop. Lean checks each summary
   and each loop as a theorem of its own, so the choice needs no trust. -/
namespace RuleReaders
open Lean Meta Elab Tactic RuleArithmetic RuleSteps

initialize registerTraceClass `vergo.readers

/-- With enough fuel, `run` returns one value, and `Q` is true for it. -/
def Holds {α : Type} (Q : α → Prop) (run : Nat → α) : Prop := ∃ y, Q y ∧ ∃ n, ∀ f, n ≤ f → run f = y

theorem Holds.here {α : Type} {Q : α → Prop} {y : α} (h : Q y) : Holds Q (fun _ => y) := ⟨y, h, 0, fun _ _ => rfl⟩
theorem Holds.now {α : Type} {Q : α → Prop} {y : α} (h : Holds Q (fun _ => y)) : Q y := by
  obtain ⟨z, q, n, e⟩ := h
  have e : y = z := e n (Nat.le_refl n)
  exact e ▸ q
theorem Holds.exists {α : Type} {run : Nat → α} {y : α} (h : Holds (fun z => z = y) run) : ∃ f, run f = y := by
  obtain ⟨z, q, n, e⟩ := h
  exact ⟨n, (e n (Nat.le_refl n)).trans q⟩
theorem Holds.same {α : Type} {Q : α → Prop} {a b : Nat → α} (h : ∀ f, a f = b f) (k : Holds Q b) : Holds Q a := by
  obtain ⟨y, q, n, e⟩ := k
  exact ⟨y, q, n, fun f hf => (h f).trans (e f hf)⟩
theorem Holds.bind {α β : Type} {Q : β → Prop} {c : Nat → α} (C : α → Nat → β)
    (h : Holds (fun y => Holds Q (C y)) c) : Holds Q (fun f => C (c f) f) := by
  obtain ⟨y, ⟨z, q, m, e'⟩, n, e⟩ := h
  exact ⟨z, q, max n m, fun f hf => by
    show C (c f) f = z
    rw [e f (by omega)]; exact e' f (by omega)⟩
/-- The passes that a loop can still make, if they are enough at some point. The code in
the loop has fuel of its own, which does not get less with each pass. -/
def Grows (left : Nat → Nat) : Prop := ∀ m, ∃ n, ∀ f, n ≤ f → m ≤ left f
theorem Grows.start : Grows (fun f => f) := fun m => ⟨m, fun _ h => h⟩
theorem Holds.next {α : Type} {Q : α → Prop} {a b : Nat → Nat → α} {left : Nat → Nat} (grows : Grows left)
    (h : ∀ f k, a f (k + 1) = b f k) (k : ∀ left, Grows left → Holds Q (fun f => b f (left f))) :
    Holds Q (fun f => a f (left f)) := by
  obtain ⟨y, q, n, e⟩ := k (fun f => left f - 1) fun m => by
    obtain ⟨n, h⟩ := grows (m + 1)
    exact ⟨n, fun f hf => by have := h f hf; show m ≤ left f - 1; omega⟩
  obtain ⟨n', h'⟩ := grows 1
  refine ⟨y, q, max n n', fun f hf => ?_⟩
  have one := h' f (by omega)
  have e := e f (by omega)
  simp only at e ⊢
  rw [← e, ← h]
  congr 1; omega

/-- A hypothesis for later, which the steps do not look at. -/
@[irreducible] def Later (p : Prop) : Prop := p
theorem later_less {a b n : Nat} (h : a < b) (k : Later (b < n + 1)) : a < n := by
  unfold Later at k; omega
theorem not_false {b : Bool} (h : ¬ b = false) : b = true := by simpa using h
theorem not_true {b : Bool} (h : ¬ b = true) : b = false := by simpa using h

/-- A type taken apart into numbers, lists and other values. `owner` and `field` say
where a value is, so that the same field of two readers can be found. -/
inductive Shape where
  | leaf (type : Expr) (owner field : Name)
  | node (type ctor : Expr) (parts : Array Shape)
  deriving Inhabited

partial def shapeOf (type : Expr) (owner field : Name := .anonymous) : MetaM Shape := do
  let type ← whnfR type
  if let some name := type.getAppFn.constName? then
    if name == ``Prod || ((`GoRecords).isPrefixOf name && isStructure (← getEnv) name) then
      let info := getStructureCtor (← getEnv) name
      let ctor := mkAppN (mkConst info.name type.getAppFn.constLevels!) type.getAppArgs
      let fields := getStructureFields (← getEnv) name
      let types ← forallTelescope (← inferType ctor) fun xs _ => xs.mapM (inferType ·)
      unless types.any (·.hasLooseBVars) || types.any (·.hasFVar) do
        return .node type ctor (← types.mapIdxM fun i t => shapeOf t name fields[i]!)
  return .leaf type owner field

structure Leaf where
  type : Expr
  owner : Name
  field : Name
  /-- An argument or a result of its own, not a field of one. -/
  direct : Bool
  deriving Inhabited

partial def Shape.leaves (s : Shape) (direct := true) : Array Leaf := match s with
  | .leaf type owner field => #[{ type, owner, field, direct }]
  | .node type _ parts => parts.flatMap (·.leaves (direct && type.isAppOf ``Prod))

partial def Shape.build (s : Shape) (xs : List Expr) : Expr × List Expr := match s with
  | .leaf .. => (xs.headD default, xs.drop 1)
  | .node _ ctor parts => parts.foldl (init := (ctor, xs)) fun (e, xs) p => let (x, xs) := p.build xs; (mkApp e x, xs)

partial def Shape.split (s : Shape) (e : Expr) : MetaM (Array Expr) := match s with
  | .leaf .. => return #[e]
  | .node type ctor parts => do
    let e ← whnfCore e
    let n := ctor.getAppNumArgs
    if e.getAppFn == ctor.getAppFn && e.getAppNumArgs == n + parts.size then
      let args := e.getAppArgs
      return (← parts.mapIdxM fun i p => p.split args[n + i]!).flatten
    let name := type.getAppFn.constName!
    return (← parts.mapIdxM fun i p => do p.split (← whnfCore (mkProj name i e))).flatten

/-- The fields of a struct that a function compares, as in `r.i >= len(r.s)`. -/
def comparedFields (code : Expr) (found : NameSet) : NameSet := Id.run do
  let mut out := found
  for c in code.collectOuter fun e => e.isAppOfArity ``LT.lt 4 || e.isAppOfArity ``LE.le 4 || e.isAppOfArity ``GE.ge 4 || e.isAppOfArity ``GT.gt 4 do
    let fields := c.getUsedConstants.filter ((`GoRecords).isPrefixOf ·)
    for a in fields do for b in fields do
      if a != b && a.getPrefix == b.getPrefix then out := out.insert (a ++ b)
  return out

/-- Places in the leaves of an index and the list that it is an index of. -/
partial def Shape.pairs (compared : NameSet) (s : Shape) (start : Nat := 0) : Array (Nat × Nat) := match s with
  | .leaf .. => #[]
  | .node type _ parts => Id.run do
    let mut at_ := start
    let mut ints := #[]
    let mut lists := #[]
    let mut out := #[]
    for p in parts do
      match p with
      | .leaf t owner field =>
        if t.isConstOf ``Int then ints := ints.push (at_, owner ++ field) else if t.isAppOf ``List then lists := lists.push (at_, owner ++ field)
      | .node .. => out := out ++ p.pairs compared at_
      at_ := at_ + p.leaves.size
    unless type.isAppOf ``Prod do
      for i in ints do for l in lists do
        if compared.contains (i.2 ++ l.2) then out := out.push (i.1, l.1)
    return out

def buildAll (shapes : Array Shape) (xs : Array Expr) : Array Expr := Id.run do
  let mut xs := xs.toList
  let mut out := #[]
  for s in shapes do
    let (e, rest) := s.build xs
    out := out.push e
    xs := rest
  return out

def pairsOf (compared : NameSet) (shapes : Array Shape) : Array (Nat × Nat) := Id.run do
  let mut at_ := 0
  let mut out := #[]
  for s in shapes do
    out := out ++ s.pairs compared at_
    at_ := at_ + s.leaves.size
  return out

def sizeOfList (l : Expr) : MetaM Expr := do mkAppOptM ``Nat.cast #[mkConst ``Int, none, ← mkAppM ``List.length #[l]]
def sizeOfWord (x : Expr) : MetaM Expr := do mkAppOptM ``Nat.cast #[mkConst ``Int, none, ← mkAppM ``BitVec.toNat #[x]]
def isErrorKind (l : Leaf) : Bool := l.owner == `GoRecords.Error && l.type.isAppOf ``BitVec
def isWord (l : Leaf) : Bool := l.type.isAppOf ``BitVec

/-- What a summary asks of the arguments. The numbers are places in the leaves. -/
inductive Need where
  | positive (i : Nat)
  | inside (i l : Nat)
  | short (l : Nat)
  | size (l n : Nat)
  deriving BEq, Repr

def Need.fact (xs : Array Expr) (most : Expr) : Need → MetaM Expr
  | .positive i => mkLe (mkIntLit 0) xs[i]!
  | .inside i l => do mkLe xs[i]! (← sizeOfList xs[l]!)
  | .short l => do mkLe (← sizeOfList xs[l]!) most
  | .size l n => do mkEq (← sizeOfList xs[l]!) (mkIntLit n)

structure Summary where
  /-- Arguments that are constants. -/
  constants : Array (Option Expr)
  needs : Array Need
  proof : Expr

/-- The loop that the steps are in. -/
structure Frame where
  run : Name
  states : Nat

/-- The end of a pass: the goals that the next one asks for, and its state. -/
structure Back where
  less : MVarId
  holds : MVarId
  next : Array Expr

structure Memory where
  summaries : IO.Ref (NameMap (Array Summary))
  /-- Functions with the same code have one name here. -/
  names : IO.Ref (NameMap Name)
  codes : IO.Ref (Std.HashMap Expr Name)
  back : IO.Ref (Array Back)
  /-- The conditions that the steps did not know. -/
  asked : IO.Ref (Array Expr)
  /-- The pairs of fields that the code compares. -/
  compared : NameSet
  /-- The greatest length of a list. -/
  most : Option Expr
  /-- Functions that the steps go through, although they have calls or loops. -/
  through : NameSet

/-- The functions of the model in the code of `name`, and whether that is a pass of a loop. -/
def callsOf (name : Name) : MetaM (Array (Name × Bool)) := do
  let env ← getEnv
  let mut out := #[]
  for part in [`implementation, `entry, `step] do
    let some (.defnInfo info) := env.find? (name.getPrefix ++ part) | continue
    for c in info.value.getUsedConstants do
      if c != name && c.getString! == "implementation" then out := out.push (c, part == `step)
  return out

/-- The pairs of fields that `name` and the functions that it calls compare. -/
partial def comparedBy (name : Name) (seen : IO.Ref NameSet) (found : NameSet) : MetaM NameSet := do
  if (← seen.get).contains name then return found
  seen.modify (·.insert name)
  let mut out := found
  for part in [`implementation, `entry, `step] do
    if let some (.defnInfo info) := (← getEnv).find? (name.getPrefix ++ part) then out := comparedFields info.value out
  for c in ← callsOf name do out ← comparedBy c.1 seen out
  return out

def hasLoop (name : Name) : MetaM Bool := return (← getEnv).contains (name.getPrefix ++ `run)
def isLarge (name : Name) : MetaM Bool := do return (← hasLoop name) || !(← callsOf name).isEmpty

/-- How often a function is in some code. -/
partial def occurrences (name : Name) : Expr → Nat
  | .const n _ => if n == name then 1 else 0
  | .app f a => occurrences name f + occurrences name a
  | .lam _ t b _ | .forallE _ t b _ => occurrences name t + occurrences name b
  | .letE _ t v b _ => occurrences name t + occurrences name v + occurrences name b
  | .mdata _ b | .proj _ _ b => occurrences name b
  | _ => 0

/-- A rule usually calls one function, which calls one that does the work. The steps
go through these, so that nothing about them is lost. -/
partial def onlyCalls (name : Name) (found : NameSet) : MetaM NameSet := do
  let found := found.insert name
  let large ← (← callsOf name).filterM fun c => isLarge c.1
  let names := large.foldl (fun s c => s.insert c.1) ({} : NameSet)
  if names.size != 1 || large.any (·.2) then return found
  -- What a second call does would be the same work again.
  let mut uses := 0
  for part in [`implementation, `entry] do
    if let some (.defnInfo info) := (← getEnv).find? (name.getPrefix ++ part) then
      uses := uses + (occurrences large[0]!.1 info.value)
  if uses > 1 then return found
  onlyCalls large[0]!.1 found

/-- A function with the same code as `name`, always the same one. -/
partial def Memory.sameCode (m : Memory) (name : Name) : MetaM Name := do
  if let some n := (← m.names.get).find? name then return n
  let some (.defnInfo info) := (← getEnv).find? name | return name
  let mut same := name
  unless ← hasLoop name do
    let mut code := info.value
    for c in code.getUsedConstants do
      if c != name && c.getString! == "implementation" then
        let to ← m.sameCode c
        code := code.replace fun e => if e.isConstOf c then some (mkConst to) else none
    match (← m.codes.get)[code]? with
    | some n => same := n
    | none => m.codes.modify (·.insert code name)
  m.names.modify (·.insert name same)
  return same

/-- Prove a fact about numbers as the steps do. -/
def numberFact? (p : Expr) : TacticM (Option Expr) := do
  let ctx ← (← Simp.Context.mkDefault).setLctxInitIndices
  return (← Simp.SimpM.run ctx {} {} (number? p)).1

/-- Use the equation `h` to get rid of a variable, but not of one that is older than
the loop which the steps are in. What the loop keeps can mention that. -/
def replaceVariable? (g : MVarId) (h : LocalDecl) (a b : Expr) : MetaM (Option MVarId) := do
  let lctx ← getLCtx
  let start := ((lctx.findFromUserName? `again).map (·.index)).getD 0
  let age (e : Expr) : Nat := if e.isFVar then ((lctx.find? e.fvarId!).map (·.index + 1)).getD 0 else 0
  let left := age a > age b
  if (if left then age a else age b) ≤ start then return none
  return (← observing? (substCore g h.fvarId (symm := !left))).map (·.2)

/-- The number of a constant word. -/
def wordValue? (e : Expr) : Option Nat := do
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[t, n, _]) => guard (t.isAppOfArity ``BitVec 1); let k ← n.rawNatLit?; let w ← t.appArg!.nat? <|> t.appArg!.rawNatLit?; return k % 2 ^ w
  | (``BitVec.ofNat, #[w, n]) => let k ← n.nat? <|> n.rawNatLit?; let w ← w.nat? <|> w.rawNatLit?; return k % 2 ^ w
  | _ => none

/-- Use what is known in facts of the form `p → q`: leave out those with a wrong `p`,
and those with a right one become `q`. -/
partial def resolve (g : MVarId) : TacticM (Option MVarId) := g.withContext do
  let facts ← (← factsOf).mapM fun d => return (d, ← instantiateMVars d.type)
  for (d, t) in facts do
    let known := t.replace fun e => do
      guard (e.isAppOfArity ``BitVec.toNat 2)
      let n ← wordValue? e.appArg!
      return mkNatLit n
    if known != t then return ← resolve (← g.replaceLocalDeclDefEq d.fvarId known)
    if t.isFalse then
      g.assign (← mkFalseElim (← g.getType) d.toExpr)
      return none
    if let some (_, a, b) := t.not?.bind (·.eq?) then
      if a == b then
        g.assign (← mkAbsurd (← g.getType) (← mkEqRefl a) d.toExpr)
        return none
    if let some (_, a, b) := t.eq? then
      if a.isFVar || b.isFVar then
        if a == b then return ← resolve (← g.clear d.fvarId)
        if let some g ← replaceVariable? g d a b then return ← resolve g
      if let (some x, some y) := (← getBitVecValue? a, ← getBitVecValue? b) then
        if x.2.toNat != y.2.toNat then
          g.assign (← mkAbsurd (← g.getType) d.toExpr (← mkDecideProof (mkNot t)))
          return none
      if (a.isConstOf ``true && b.isConstOf ``false) || (a.isConstOf ``false && b.isConstOf ``true) then
        g.assign (← mkAbsurd (← g.getType) d.toExpr (← mkDecideProof (mkNot t)))
        return none
    if let .forallE _ p q _ := t then
      if q.hasLooseBVars || !(← isProp p) then continue
      let some (_, a, b) := p.eq? | continue
      let right : Option Expr ← if a == b then pure (some (← mkEqRefl a)) else
        pure ((facts.find? (·.2 == p)).map (·.1.toExpr))
      if let some h := right then
        let (_, g) ← (← g.assert `h q (mkApp d.toExpr h)).intro1
        return ← resolve (← g.clear d.fvarId)
      let isConstant (e : Expr) := !e.hasFVar && !e.hasMVar
      if (isConstant a && isConstant b) || facts.any (·.2 == mkNot p) then
        return ← resolve (← g.clear d.fvarId)
  return g

theorem word_less {w : Nat} {a b : BitVec w} (h : a < b) : (a.toNat : Int) < b.toNat := by
  have := BitVec.lt_def.mp h; omega
theorem word_most {w : Nat} {a b : BitVec w} (h : a ≤ b) : (a.toNat : Int) ≤ b.toNat := by
  have := BitVec.le_def.mp h; omega
theorem word_not_less {w : Nat} {a b : BitVec w} (h : ¬ a < b) : (b.toNat : Int) ≤ a.toNat := by
  have := mt BitVec.lt_def.mpr h; omega
theorem word_not_most {w : Nat} {a b : BitVec w} (h : ¬ a ≤ b) : (b.toNat : Int) < a.toNat := by
  have := mt BitVec.le_def.mpr h; omega

/-- Use the case `h : c` or `h : ¬ c` that was added last. -/
def learn (g : MVarId) : TacticM (Option MVarId) := g.withContext do
  let some d := (← getLCtx).lastDecl | return some g
  let p ← instantiateMVars d.type
  if ← comparesNumbers p then
    if let some h ← numberFact? (mkConst ``False) then
      g.assign (← mkFalseElim (← g.getType) h)
      return none
  let order := p.not?.getD p
  if (order.isAppOfArity ``LT.lt 4 || order.isAppOfArity ``LE.le 4) && order.appFn!.appFn!.appFn!.appArg!.isAppOf ``BitVec then
    let less := order.isAppOf ``LT.lt
    let name := if p == order then (if less then ``word_less else ``word_most) else if less then ``word_not_less else ``word_not_most
    let h ← mkAppM name #[d.toExpr]
    let (_, g) ← (← g.assert `h (← instantiateMVars (← inferType h)) h).intro1
    return ← resolve g
  if let some (t, a, b) := p.not?.bind (·.eq?) then
    let h ← if t.isConstOf ``Bool && b.isConstOf ``false then mkAppM ``not_false #[d.toExpr]
      else if t.isConstOf ``Bool && b.isConstOf ``true then mkAppM ``not_true #[d.toExpr]
      else mkExpectedTypeHint (← mkAppM ``Ne.symm #[d.toExpr]) (mkNot (← mkEq b a))
    let (_, g) ← (← g.assert `h (← instantiateMVars (← inferType h)) h).intro1
    return ← resolve g
  resolve g

/-- Go on with both cases of a condition. -/
def cases? (g : MVarId) (c : Expr) : TacticM (List MVarId) := g.withContext do
  let c := c.not?.getD c
  let (yes, no) ← g.byCases c `h
  return (← [yes.mvarId, no.mvarId].filterMapM (learn ·))

/-- Prove `p`, which can have the form `a → b`. -/
partial def fact? (r : Rules) (p : Expr) : TacticM (Option Expr) := do
  let saved ← saveState
  try
    let m ← mkFreshExprSyntheticOpaqueMVar p
    if let .forallE _ _ b _ := p then
      if b.hasLooseBVars then return none
      let (_, g) ← m.mvarId!.intro1
      -- Knowing the case can show that it is impossible.
      if let some g ← learn g then
        let some h ← g.withContext do fact? r (← instantiateMVars (← g.getType)) | saved.restore; return none
        g.assign h
      return some (← instantiateMVars m)
    let v ← r.eval p
    if v.expr.isTrue then return some (← mkOfEqTrue (← v.getProof))
    if ← comparesNumbers v.expr then
      if let some h ← numberFact? v.expr then return some (← mkEqMPR (← v.getProof) h)
    saved.restore
    return none
  catch _ =>
    saved.restore
    return none

/-- The largest `k` up to a limit for which `p k` is true, if it is true for 0. It is
none if `p` does not matter here. -/
def largest (r : Rules) (p : Nat → Expr) (limit : Nat) : TacticM (Except Unit Nat) := do
  unless (← fact? r (p 0)).isSome do return .error ()
  if (← fact? r (p limit)).isSome then return .ok limit
  let mut low := 0
  let mut high := limit
  -- Most are small.
  for k in [1, 4, 16, 64] do
    if low < k && k < high && low * 4 + 1 ≥ k then
      if (← fact? r (p k)).isSome then low := k else high := k
  while low + 1 < high do
    let mid := (low + high) / 2
    if (← fact? r (p mid)).isSome then low := mid else high := mid
  return .ok low

def nodes (e : Expr) : Nat := e.sizeWithoutSharing
/-- Larger values get a name. A byte of the input or a part of it is smaller. -/
def large : Nat := 150

/-- Give large values in the arguments of the constructor `made` names of their own. Of a
list, its length stays known. -/
def nameValues (r : Rules) (g : MVarId) (made : Expr) (around : Expr → MetaM Expr) : TacticM MVarId := g.withContext do
  let isLargeWord (e : Expr) : MetaM Bool := do
    if e.hasLooseBVars || nodes e ≤ large then return false
    if e.isApp && !e.getAppFn.isLambda then return (← whnfR (← inferType e)).isAppOfArity ``BitVec 1 else return false
  let found : IO.Ref (Array Expr) ← IO.mkRef #[]
  let args := made.getAppArgs
  let first := args.size - (← forallTelescope (← inferType made.getAppFn) fun xs _ => return (← xs.filterM fun x => return !(← isType x)).size)
  let mut leaves := #[]
  let mut shapes := #[]
  for a in args[first:] do
    let s ← shapeOf (← inferType a)
    shapes := shapes.push s
    leaves := leaves ++ (← s.split a)
  let collect (e : Expr) : MetaM Unit := do
    discard <| Core.transform e (pre := fun e => do
      if e.isLambda || e.isForall then return .done e
      if ← isLargeWord e then
        found.modify fun a => if a.contains e then a else a.push e
        return .done e
      return .continue)
  let kinds ← leaves.mapM fun e => do whnfR (← inferType e)
  for (e, t) in leaves.zip kinds do
    if t.isAppOfArity ``BitVec 1 || t.isConstOf ``Int then collect e
  let words ← found.get
  let target ← g.getType
  let wordTypes ← words.mapM (inferType ·)
  let result ← withLocalDeclsDND (wordTypes.mapIdx fun i t => (Name.mkSimple s!"word{i}", t)) fun ws => do
    let short (e : Expr) : Expr := e.replace fun e => (words.findIdx? (· == e)).map (ws[·]!)
    -- The rest, one after another.
    let rec go (i : Nat) (done : Array Expr) (vars : Array Expr) (values : Array Expr) : TacticM (MVarId × Expr) := do
      if h : i < leaves.size then
        let e := short leaves[i]
        let t := kinds[i]!
        if t.isConstOf ``Int && nodes e > large then
          withLocalDeclD `n t fun x => do withLocalDeclD `h (← mkEq x e) fun h => do
            go (i + 1) (done.push x) (vars ++ #[x, h]) (values ++ #[leaves[i], ← mkEqRefl leaves[i]])
        else if t.isAppOfArity ``List 1 && nodes e > large then
          let size ← r.eval (← sizeOfList leaves[i])
          let size ← if nodes size.expr > 200 then pure { expr := ← sizeOfList leaves[i] : Simp.Result } else pure size
          withLocalDeclD `part t fun x => do withLocalDeclD `h (← mkEq (← sizeOfList x) size.expr) fun h => do
            go (i + 1) (done.push x) (vars ++ #[x, h]) (values ++ #[leaves[i], ← size.getProof])
        else go (i + 1) (done.push e) vars values
      else
        let made' := mkAppN made.getAppFn (args[:first].toArray ++ buildAll shapes done)
        let some old := target.getAppArgs[1]? | throwError "no goal"
        let new ← mkForallFVars (ws ++ vars) (mkApp3 (mkConst ``Holds) target.getAppArgs[0]! old (← around made'))
        let m ← withLCtx (← g.getDecl).lctx (← g.getDecl).localInstances do mkFreshExprSyntheticOpaqueMVar new
        return (m.mvarId!, mkAppN m (words ++ values))
    go 0 #[] #[] #[]
  g.assign result.2
  let (_, g) ← result.1.intros
  return g

/-- The goal `Holds Q code`: the type of the result, `Q` and `code`. -/
def codeOf (g : MVarId) : MetaM (Expr × Expr × Expr) := do
  let target ← instantiateMVars (← g.getType)
  let (``Holds, #[α, Q, code]) := target.getAppFnArgs | throwError "no code"
  return (α, Q, code)

def goal (α Q code : Expr) : Expr := mkApp3 (mkConst ``Holds) α Q code

/-- Go on with other code that returns the same. `proof` can use `f`. -/
def becomes (g : MVarId) (f α Q code now proof : Expr) : TacticM MVarId := do
  let now' ← mkLambdaFVars #[f] now
  let same ← mkLambdaFVars #[f] proof
  let m ← withLCtx (← g.getDecl).lctx (← g.getDecl).localInstances do mkFreshExprSyntheticOpaqueMVar (goal α Q now')
  g.assign (mkAppN (mkConst ``Holds.same) #[α, Q, code, now', same, m])
  return m.mvarId!

/-- The hypothesis with this name for later. -/
def later (name : Name) : MetaM (Expr × Expr) := do
  let some d := (← getLCtx).findFromUserName? name | throwError "no {name}"
  let (``Later, #[p]) := (← instantiateMVars d.type).getAppFnArgs | throwError "no {name}"
  return (d.toExpr, p)

mutual

/-- Follow the code of the goal `Holds Q code` to all its ends. For each it returns
the goal `Q result`. -/
partial def follow (r : Rules) (m : Memory) (frame : Option Frame) (g : MVarId) (steps : Nat) : TacticM (Array MVarId) := g.withContext do
  if steps == 0 then throwError "too many steps"
  checkSystem "steps"
  let (α, Q, code) ← codeOf g
  if code.sizeWithoutSharing > 400000 then throwError "the goal is too large"
  let on (g : MVarId) := follow r m frame g (steps - 1)
  let next : TacticM (Array MVarId) ← withLocalDeclD `f (mkConst ``Nat) fun f => do
    let lhs := (code.beta #[f]).headBeta
    let at_ ← focus lhs
    let x := at_.first
    let some name := x.getAppFn.constName? | throwError "stuck at {x}"
    let own ← inferType x
    let arguments : MetaM Simp.Result := do
      let mut new : Simp.Result := { expr := x.getAppFn }
      for a in x.getAppArgs do new ← Simp.mkCongr new (← if a == f || (← isType a) then pure { expr := a } else r.eval a)
      return new
    let congr (h : Expr) : MetaM Expr := do
      let l ← withLocalDeclD `x own fun z => do mkLambdaFVars #[z] (at_.fill z)
      mkCongrArg l h
    let env ← getEnv
    if isOutcome own && env.isConstructor name then
      let new ← arguments
      if new.expr.containsFVar f.fvarId! then throwError "the result needs fuel"
      if x == lhs then
        let last := name.getString!
        let g' ← becomes g f α Q code new.expr (← new.getProof)
        if last != "done" then
          return g'.withContext do
            let some h ← numberFact? (mkConst ``False) | throwError "does not return: {x}"
            g'.assign (← mkFalseElim (← g'.getType) h)
            return #[]
        let q ← withLCtx (← g.getDecl).lctx (← g.getDecl).localInstances do mkFreshExprSyntheticOpaqueMVar (Q.beta #[new.expr])
        g'.assign (mkApp4 (mkConst ``Holds.here) α Q new.expr q)
        return pure #[q.mvarId!]
      let some waiting := at_.waiting | throwError "stuck at {x}"
      let isMatch := (← getMatcherInfo? waiting.getAppFn.constName!).isSome
      -- What waits, with the result of `x` in it.
      let onward (made : Expr) : MetaM Expr := do
        let waiting := waiting.replace fun e => if e == x then some made else none
        let body ← if isMatch then pure waiting else pure ((← delta? waiting).getD waiting).headBeta
        let next := at_.around (← whnfCore body)
        withLocalDeclD `f (mkConst ``Nat) fun f' => mkLambdaFVars #[f'] (next.replaceFVar f f')
      let g' ← becomes g f α Q code (at_.fill new.expr) (← congr (← new.getProof))
      let g' ← nameValues r g' new.expr onward
      return on g'
    if name.getString! == "run" && isOutcome own then
      if at_.waiting.isSome then
        let inner ← nested g f α Q own x at_.fill
        return do
          let mut out := #[]
          for g in ← follow r m frame inner (steps - 1) do out := out ++ (← on (← heads g))
          return out
      if let some fr := frame then if fr.run == name then
        let args ← arguments
        let g' ← becomes g f α Q code args.expr (← args.getProof)
        return do again m fr g' args.expr; return #[]
      return loop r m g x f (steps - 1)
    if name.getString! == "implementation" && !m.through.contains name && (← isLarge name) then
      let args ← arguments
      let g' ← becomes g f α Q code (at_.fill args.expr) (← congr (← args.getProof))
      let inner ← nested g' f α Q own args.expr at_.fill
      let call ← mkLambdaFVars #[f] args.expr
      return do
        let mut out := #[]
        if let some g ← useSummary r m inner own call then out := out ++ (← on g)
        return out
    -- Any other step is an equation.
    let (found, now) ← withLocalDeclD `y α fun y => do
      let one ← mkFreshExprSyntheticOpaqueMVar (← mkEq lhs y)
      match ← r.step one.mvarId! with
      | .go g' =>
        if (← g'.getDecl).lctx.decls.size != (← getLCtx).decls.size then
          let c ← g'.withContext do return (← instantiateMVars (← getLCtx).lastDecl.get!.type)
          return (Except.error c, lhs)
        let some (_, now, _) := (← instantiateMVars (← g'.getType)).eq? | throwError "no code"
        let h ← withLocalDeclD `h (← mkEq now y) fun h => do
          g'.assign h
          mkLambdaFVars #[y, h] (← instantiateMVars one)
        return (.ok (mkApp2 h now (← mkEqRefl now)), now)
      | .split _ c => return (Except.error c, lhs)
      | .search .. => throwError "a text to take apart"
      | .finish _ => throwError "stuck at {x}"
    match found with
    | .ok proof =>
      let g ← becomes g f α Q code now proof
      return on g
    | .error c =>
      if c.containsFVar f.fvarId! then throwError "the condition needs fuel"
      return do
        m.asked.modify (·.push c)
        let mut out := #[]
        for g in ← cases? g c do out := out ++ (← on g)
        return out
  next
where
  /-- `Holds (fun y => Holds Q (rest y)) call` from the code `rest call`. -/
  nested (g : MVarId) (f α Q own x : Expr) (fill : Expr → Expr) : TacticM MVarId := do
    let around ← withLocalDeclD `x own fun z => do mkLambdaFVars #[z, f] (fill z)
    let call ← mkLambdaFVars #[f] x
    let Q' ← withLocalDeclD `x own fun z => do mkLambdaFVars #[z] (goal α Q (around.beta #[z]))
    let m ← withLCtx (← g.getDecl).lctx (← g.getDecl).localInstances do mkFreshExprSyntheticOpaqueMVar (goal own Q' call)
    g.assign (mkAppN (mkConst ``Holds.bind) #[own, α, Q, call, around, m])
    return m.mvarId!
  heads (g : MVarId) : TacticM MVarId := do g.replaceTargetDefEq (← instantiateMVars (← g.getType)).headBeta
  /-- The end of a pass. -/
  again (m : Memory) (fr : Frame) (g : MVarId) (x : Expr) : TacticM Unit := g.withContext do
    let args := x.getAppArgs
    let states := args[args.size - fr.states:].toArray
    let shapes ← states.mapM fun s => do shapeOf (← inferType s)
    let next := (← (shapes.zip states).mapM fun (s, e) => s.split e).flatten
    let (h, p) ← later `again
    let p ← instantiateForall p next
    let .forallE _ less rest _ := p | throwError "no loop"
    let .forallE _ holds _ _ := rest | throwError "no loop"
    let a ← mkFreshExprSyntheticOpaqueMVar less
    let b ← mkFreshExprSyntheticOpaqueMVar holds
    let some left := (← getLCtx).findFromUserName? `left | throwError "no loop"
    let some grows := (← getLCtx).findFromUserName? `grows | throwError "no loop"
    g.assign (mkApp4 (mkAppN h next) a b left.toExpr grows.toExpr)
    m.back.modify (·.push { less := a.mvarId!, holds := b.mvarId!, next })

/-- Go past a loop: find out what stays true in it, and why it ends. It returns
the goals for its results. -/
partial def loop (r : Rules) (m : Memory) (g : MVarId) (x f₀ : Expr) (steps : Nat) : TacticM (Array MVarId) := g.withContext do
  let (α, Q, _) ← codeOf g
  let name := x.getAppFn.constName!
  let args := x.getAppArgs
  let count := (← forallTelescope (← inferType (mkConst (α.getAppFn.constName! ++ `next))) fun xs _ => return xs.size)
  let fuel := args.size - count - 1
  let entry ← args[fuel + 1:].toArray.mapM fun a => return (← r.eval a).expr
  -- The simplest form is the same by definition or after rewriting.
  let same ← args[fuel + 1:].toArray.mapM fun a => do (← r.eval a).getProof
  let shapes ← entry.mapM fun s => do shapeOf (← inferType s)
  let values := (← (shapes.zip entry).mapM fun (s, e) => s.split e).flatten
  let leaves := shapes.flatMap (·.leaves)
  let decls := leaves.mapIdx fun i l => (Name.mkSimple s!"s{i}", l.type)
  let code (f fuel' : Expr) (ss : Array Expr) : Expr :=
    mkAppN x.getAppFn (args[:fuel].toArray.map (·.replaceFVar f₀ f) ++ #[fuel'] ++ buildAll shapes ss)
  let numbers ← mkArrow (mkConst ``Nat) (mkConst ``Nat)
  let body (ss : Array Expr) : MetaM Expr := withLocalDeclD `left numbers fun left => do
    withLocalDeclD `grows (mkApp (mkConst ``Grows) left) fun grows => do
      let now ← withLocalDeclD `f (mkConst ``Nat) fun f => do mkLambdaFVars #[f] (code f (mkApp left f) ss)
      mkForallFVars #[left, grows] (goal α Q now)
  let abstract' (f : Array Expr → MetaM Expr) : MetaM Expr := withLocalDeclsDND decls fun ss => do mkLambdaFVars ss (← f ss)
  let sizes ← values.mapIdxM fun i v => do
    if leaves[i]!.type.isAppOf ``List then return (← r.eval (← sizeOfList v)).expr else return v
  -- What could stay true, all of it true at the start.
  let holdsNow (c : Expr) : TacticM Bool := do return (← fact? r (c.beta values)).isSome
  let mut facts : Array Expr := #[]
  let mut later' : Array Expr := #[]
  for i in [0:leaves.size] do
    let t := leaves[i]!.type
    if t.isConstOf ``Unit then continue
    facts := facts.push (← abstract' fun ss => mkEq ss[i]! values[i]!)
    if t.isAppOf ``List then
      later' := later'.push (← abstract' fun ss => do mkEq (← sizeOfList ss[i]!) sizes[i]!)
      for j in [0:leaves.size] do
        if leaves[j]!.type.isConstOf ``Int then
          later' := later'.push (← abstract' fun ss => do
            mkEq (mkIntSub (← sizeOfList ss[i]!) ss[j]!) (mkIntSub sizes[i]! values[j]!))
    -- An error that a struct keeps stays.
    if t.isConstOf ``Bool then
      later' := later'.push (← abstract' fun ss => do mkArrow (← mkEq ss[i]! (mkConst ``false)) (← mkEq values[i]! (mkConst ``false)))
    if isErrorKind leaves[i]! then
      let none' ← mkNumeral t 0
      later' := later'.push (← abstract' fun ss => do mkArrow (← mkEq ss[i]! none') (← mkEq values[i]! none'))
    if t.isConstOf ``Int then
      later' := later'.push (← abstract' fun ss => mkLe values[i]! ss[i]!)
      later' := later'.push (← abstract' fun ss => mkLe ss[i]! values[i]!)
  -- One number grows at most as much as another one, as in `if heavy { n++ }; all++`.
  let ints := (Array.range leaves.size).filter fun i => leaves[i]!.type.isConstOf ``Int
  if ints.size ≤ 6 then
    for i in ints do for j in ints do
      if i != j then later' := later'.push (← abstract' fun ss => mkLe (mkIntSub ss[i]! values[i]!) (mkIntSub ss[j]! values[j]!))
  for (i, l) in pairsOf m.compared shapes do
    later' := later'.push (← abstract' fun ss => mkLe (mkIntLit 0) ss[i]!)
    later' := later'.push (← abstract' fun ss => do mkLe ss[i]! (← sizeOfList ss[l]!))
    if let some most := m.most then
      later' := later'.push (← abstract' fun ss => do mkLe (← sizeOfList ss[l]!) most)
    -- A list that grows with each part that the code reads.
    for j in [0:leaves.size] do
      if leaves[j]!.type.isAppOf ``List && j != l then
        for k in [1, 2, 3, 4, 8] do
          later' := later'.push (← abstract' fun ss => do
            mkLe (mkIntMul (mkIntLit k) (mkIntSub (← sizeOfList ss[j]!) sizes[j]!)) (mkIntSub ss[i]! values[i]!))
  facts := facts ++ (← later'.filterM holdsNow)
  let mut measures : Array Expr := #[]
  for (i, l) in pairsOf m.compared shapes do
    measures := measures.push (← abstract' fun ss => do mkAppM ``Int.toNat #[mkIntSub (← sizeOfList ss[l]!) ss[i]!])
  let before := (← getLCtx).getFVarIds
  let mut tried : Array Expr := #[]
  let (outerBack, outerAsked) := (← m.back.get, ← m.asked.get)
  for _ in [0:12] do
    let measure ← mkFreshExprSyntheticOpaqueMVar (← withLocalDeclsDND decls fun ss => mkForallFVars ss (mkConst ``Nat))
    let kept ← abstract' fun ss => do return facts.foldr (fun p q => mkAnd (p.beta ss) q) (mkConst ``True)
    let one (n : Expr) (last : Expr → Expr) : MetaM Expr := withLocalDeclsDND decls fun ss => do
      mkForallFVars ss (← mkArrow (last (← mkLt (mkAppN measure ss) n)) (← mkArrow (kept.beta ss) (← body ss)))
    let motive ← withLocalDeclD `n (mkConst ``Nat) fun n => do mkLambdaFVars #[n] (← one n id)
    let type ← withLocalDeclD `n (mkConst ``Nat) fun n => do
      let rest ← withLocalDeclsDND decls fun ss => do
        let mut out ← body ss
        for p in facts.reverse do out ← mkArrow (p.beta ss) out
        out ← mkArrow (mkApp (mkConst ``Later) (← mkLt (mkAppN measure ss) (mkNatAdd n (mkNatLit 1)))) out
        mkForallFVars ss out
      mkForallFVars #[n] (.forallE `again (mkApp (mkConst ``Later) (motive.beta #[n])) rest .default)
    let pass ← mkFreshExprSyntheticOpaqueMVar type
    let (_, g1) ← pass.mvarId!.introN 2 [`n, `again]
    let (ss, g1) ← g1.introN decls.size (decls.map (·.1)).toList
    let (_, g1) ← g1.introN 1 [`less]
    let (_, g1) ← g1.introNP facts.size
    let (old, g1) ← g1.introN 2 [`before, `growing]
    m.back.set #[]
    m.asked.set #[]
    let mut ends := #[]
    let mut backs := #[]
    let mut failed : Option Exception := none
    -- One pass of the loop.
    let g2 ← g1.withContext do
      let (_, _, code') ← codeOf g1
      withLocalDeclD `f (mkConst ``Nat) fun f => withLocalDeclD `k (mkConst ``Nat) fun k => do
        let y := (code'.beta #[f]).headBeta
        let passes (n : Expr) : Expr := mkAppN y.getAppFn (y.getAppArgs.set! fuel n)
        let some body ← unfoldOnce (passes (mkNatAdd k (mkNatLit 1))) | throwError "no pass"
        let a ← mkLambdaFVars #[f, k] (passes k)
        let b ← mkLambdaFVars #[f, k] body.expr
        let h ← mkLambdaFVars #[f, k] (← body.getProof)
        let rest ← withLocalDeclD `left numbers fun left => withLocalDeclD `grows (mkApp (mkConst ``Grows) left) fun grows => do
          let now ← withLocalDeclD `f (mkConst ``Nat) fun f => do mkLambdaFVars #[f] (b.beta #[f, mkApp left f])
          mkForallFVars #[left, grows] (goal α Q now)
        let next ← withLCtx (← g1.getDecl).lctx (← g1.getDecl).localInstances do mkFreshExprSyntheticOpaqueMVar rest
        g1.assign (mkAppN (mkConst ``Holds.next) #[α, Q, a, b, mkFVar old[0]!, mkFVar old[1]!, h, next])
        return (← next.mvarId!.introN 2 [`left, `grows]).2
    if let some g2 ← resolve g2 then
      -- Without a fact from a condition of the loop, a pass can seem to panic.
      let summaries ← m.summaries.get
      try
        ends ← follow r m (some { run := name, states := count }) g2 (steps - 1)
        backs ← m.back.get
      catch e =>
        m.summaries.set summaries
        failed := some e
    -- What each pass keeps.
    let mut ok : Array Bool := facts.map fun _ => true
    let mut proofs : Array (Array Expr) := #[]
    for b in backs do
      let mut ps := #[]
      let wanted := parts (← instantiateMVars (← b.holds.getType))
      for i in [0:facts.size] do
        if ok[i]! then
          match ← b.holds.withContext do fact? r wanted[i]! with
          | some p => ps := ps.push p
          | none => ok := ok.set! i false
      proofs := proofs.push ps
    -- Conditions of the loop, such as `i < n`, give `i ≤ n`.
    let mut added := #[]
    for c in ← m.asked.get do
      let c := c.not?.getD c
      -- The facts say that the numbers fit.
      let c := c.replace fun e => do
        guard (e.isAppOfArity ``BitVec.toInt 2 && e.appArg!.isAppOfArity ``BitVec.ofInt 2)
        return e.appArg!.appArg!
      let some (a, b, strict) := (match c.getAppFnArgs with
        | (``LT.lt, #[t, _, a, b]) => if t.isConstOf ``Int then some (a, b, true) else none
        | (``LE.le, #[t, _, a, b]) => if t.isConstOf ``Int then some (a, b, false) else none
        | _ => none) | continue
      let vars := (collectFVars {} c).fvarIds
      unless vars.any (ss.contains ·) && vars.all fun v => ss.contains v || before.contains v do continue
      let inPass (e : MetaM Expr) : MetaM Expr := g1.withContext do mkLambdaFVars (ss.map mkFVar) (← e)
      let p ← inPass (mkLe a b)
      if tried.contains p then continue
      tried := tried.push p
      let gap := if strict then mkIntSub b a else mkIntAdd (mkIntSub b a) (mkIntLit 1)
      measures := measures.push (← inPass (mkAppM ``Int.toNat #[gap]))
      if strict then if ← holdsNow p then added := added.push p
      -- A loop that counts down.
      let q ← inPass (mkLe b (mkIntAdd a (mkIntLit 1)))
      if !strict then if ← holdsNow q then added := added.push q
    if let some e := failed then if added.isEmpty then throw e
    if ok.any (!·) || !added.isEmpty then
      facts := (facts.zip ok).filterMap (fun (f, k) => if k then some f else none) ++ added
      continue
    -- Why it ends.
    for z in measures do
      let mut lesses := #[]
      for b in backs do
        let h ← b.less.withContext do
          let (h, p) ← later `less
          let some (_, _, now, _) := p.app4? ``LT.lt | throwError "no measure"
          let now := z.beta now.getAppArgs
          let some k ← fact? r (← mkLt (z.beta b.next) now) | return none
          return some (← mkAppM ``later_less #[k, ← mkExpectedTypeHint h (← mkAppM ``Later #[← instantiateMVars (← mkLt now (← lastBound p))])])
        let some h := h | break
        lesses := lesses.push h
      if lesses.size != backs.size then continue
      measure.mvarId!.assign z
      for (b, h, ps) in backs.zip (lesses.zip proofs) do
        b.less.assign h
        b.holds.assign (← b.holds.withContext do ps.foldrM (fun p q => mkAppM ``And.intro #[p, q]) (mkConst ``True.intro))
      -- By induction on the measure.
      let start ← withLocalDeclsDND decls fun ss => do
        withLocalDeclD `h (← mkLt (z.beta ss) (mkNatLit 0)) fun h => do
          withLocalDeclD `k (kept.beta ss) fun k => do
            mkLambdaFVars (ss ++ #[h, k]) (← mkFalseElim (← body ss) (← mkAppM ``Nat.not_lt_zero #[z.beta ss, h]))
      let motive ← instantiateMVars motive
      let step ← withLocalDeclD `n (mkConst ``Nat) fun n => withLocalDeclD `again (motive.beta #[n]) fun again => do
        withLocalDeclsDND decls fun ss => do
          withLocalDeclD `h (← mkLt (z.beta ss) (mkNatAdd n (mkNatLit 1))) fun h => do
            withLocalDeclD `k (kept.beta ss) fun k => do
              let mut parts := #[]
              let mut k' := k
              for _ in facts do
                parts := parts.push (← mkAppM ``And.left #[k'])
                k' ← mkAppM ``And.right #[k']
              mkLambdaFVars (#[n, again] ++ ss ++ #[h, k]) (mkAppN pass (#[n, again] ++ ss ++ #[h] ++ parts))
      let size := z.beta values
      let mut start' := mkConst ``True.intro
      for p in facts.reverse do
        let some h ← fact? r (p.beta values) | throwError "not at the start"
        start' ← mkAppM ``And.intro #[h, start']
      let all := mkApp4 (mkConst ``Nat.rec [0]) motive start step (mkNatAdd size (mkNatLit 1))
      let whole := mkApp4 (mkAppN all values) (← mkAppM ``Nat.lt_succ_self #[size]) start'
        (mkLambda `f .default (mkConst ``Nat) (.bvar 0)) (mkConst ``Grows.start)
      -- The state in its simplest form is the same.
      let whole ← withLocalDeclD `f (mkConst ``Nat) fun f => do
        let mut h ← mkEqRefl (mkAppN x.getAppFn (args[:fuel].toArray.map (·.replaceFVar f₀ f) ++ #[f]))
        for p in same do h ← mkCongr h p
        let (_, _, code') ← codeOf g
        let now ← mkLambdaFVars #[f] (code f f values)
        return mkAppN (mkConst ``Holds.same) #[α, Q, code', now, ← mkLambdaFVars #[f] h, whole]
      g.assign whole
      m.back.set outerBack
      m.asked.set outerAsked
      return ends
    throwError "it is unknown why the loop {name} ends"
  throwError "it is unknown what the loop {name} keeps"
where
  parts (p : Expr) : Array Expr := match p.and? with
    | some (a, b) => #[a.headBeta] ++ parts b
    | none => #[]
  lastBound (p : Expr) : MetaM Expr := do
    let some (_, _, _, b) := p.app4? ``LT.lt | throwError "no measure"
    return b

/-- Use the summary of a function for the goal `Holds Q call`, or make one. -/
partial def useSummary (r : Rules) (m : Memory) (g : MVarId) (own call : Expr) : TacticM (Option MVarId) := g.withContext do
  let (_, Q, _) ← codeOf g
  let .lam _ _ x _ := call | throwError "no call"
  let args := x.getAppArgs
  let name ← m.sameCode x.getAppFn.constName!
  let given := args.filter (!·.hasLooseBVars)
  unless given.size == args.size || (given.size + 1 == args.size && args.back!.isBVar) do throwError "fuel in a call"
  let shapes ← given.mapM fun a => do shapeOf (← inferType a)
  let values := (← (shapes.zip given).mapM fun (s, e) => s.split e).flatten
  let leaves := shapes.flatMap (·.leaves)
  let constants := (values.zip leaves).map fun (v, l) =>
    if l.direct && !l.type.isAppOf ``List && !v.hasFVar && !v.hasMVar then some v else none
  let proofOf (n : Need) : TacticM (Option Expr) := do fact? r (← n.fact values (m.most.getD (mkIntLit 0)))
  let use (s : Summary) (hs : Array Expr) : TacticM (Option MVarId) := do
    let vars := (values.zip constants).filterMap fun (v, c) => if c.isSome then none else some v
    let h := mkApp (mkAppN s.proof (vars ++ hs)) Q
    let .forallE _ t _ _ ← whnfCore (← inferType h) | throwError "no summary"
    let t ← forallTelescope t fun xs b => do mkForallFVars xs b.headBeta
    let next ← mkFreshExprSyntheticOpaqueMVar t
    g.assign (mkApp h next)
    let (_, g) ← next.mvarId!.intros
    resolve g
  let known := ((← m.summaries.get).find? name).getD #[]
  for s in known do
    if s.constants == constants then
      let hs ← s.needs.mapM proofOf
      if hs.all (·.isSome) then return ← use s (hs.map (·.get!))
  -- What is true here, but only what was true for the other calls too.
  let mut wanted : Array Need := #[]
  for (i, l) in pairsOf m.compared shapes do wanted := wanted ++ #[.positive i, .inside i l]
  for i in [0:leaves.size] do
    if leaves[i]!.type.isAppOf ``List then
      if m.most.isSome then wanted := wanted.push (.short i)
      if let some n := (← r.eval (← sizeOfList values[i]!)).expr.int? then wanted := wanted.push (.size i n.toNat)
    else if leaves[i]!.direct && leaves[i]!.type.isConstOf ``Int && constants[i]!.isNone then wanted := wanted.push (.positive i)
  for s in known do if s.constants == constants then wanted := wanted.filter (s.needs.contains ·)
  let mut needs := #[]
  let mut hs := #[]
  for n in wanted do
    if needs.contains n then continue
    if let some h ← proofOf n then
      needs := needs.push n
      hs := hs.push h
  let s ← withLCtx {} {} do summarize r m name own shapes leaves constants needs (given.size < args.size)
  m.summaries.modify fun t => t.insert name (((t.find? name).getD #[]).push s)
  use s hs

/-- Find out what is true for any result of a function. -/
partial def summarize (r : Rules) (m : Memory) (name : Name) (own : Expr) (shapes : Array Shape) (leaves : Array Leaf)
    (constants : Array (Option Expr)) (needs : Array Need) (fueled : Bool) : TacticM Summary := do
  let done := if own.isAppOf `Vergo.Outcome then mkApp (mkConst `Vergo.Outcome.done) own.appArg! else mkConst (own.getAppFn.constName! ++ `done)
  let outTypes ← forallTelescope (← inferType done) fun xs _ => xs.mapM (inferType ·)
  let outShapes ← outTypes.mapM (shapeOf ·)
  let outs := outShapes.flatMap (·.leaves)
  let vars := (leaves.zip constants).filterMap fun (l, c) => if c.isSome then none else some l
  let decls := vars.mapIdx fun i l => (Name.mkSimple s!"x{i}", l.type)
  let outDecls := outs.mapIdx fun i l => (Name.mkSimple s!"r{i}", l.type)
  let all (xs : Array Expr) : Array Expr := Id.run do
    let mut rest := xs.toList
    let mut out := #[]
    for c in constants do
      match c with
      | some v => out := out.push v
      | none => out := out.push (rest.headD default); rest := rest.drop 1
    return out
  let resultOf (rs : Array Expr) : Expr := mkAppN done (buildAll outShapes rs)
  let codeFor (xs : Array Expr) : MetaM Expr := withLocalDeclD `f (mkConst ``Nat) fun f => do
    let e := mkAppN (mkConst name) (buildAll shapes (all xs))
    mkLambdaFVars #[f] (if fueled then mkApp e f else e)
  let predicate ← mkArrow own (mkSort 0)
  let truth ← withLocalDeclsDND decls fun xs => withLocalDeclsDND outDecls fun rs => mkForallFVars (xs ++ rs) (mkSort 0)
  let truth ← mkFreshExprSyntheticOpaqueMVar truth
  -- The theorem, with these facts about the results.
  let statement (facts : Array Expr) (wrap : Expr → Expr) : MetaM Expr := withLocalDeclsDND decls fun xs => do
    let hs ← needs.mapM (·.fact (all xs) (m.most.getD (mkIntLit 0)))
    let rest ← withLocalDeclD `Q predicate fun Q => do
      let k ← withLocalDeclsDND outDecls fun rs => do
        let mut out := mkApp Q (resultOf rs)
        for p in facts.reverse do out ← mkArrow (p.beta (xs ++ rs)).headBeta out
        mkForallFVars rs out
      mkForallFVars #[Q] (.forallE `ends (wrap k) (goal own Q (← codeFor xs)) .default)
    mkForallFVars xs (← hs.foldrM (mkArrow · ·) rest)
  let main ← mkFreshExprSyntheticOpaqueMVar (← statement #[truth] (mkApp (mkConst ``Later)))
  let (_, g) ← main.mvarId!.introN decls.size (decls.map (·.1)).toList
  let (_, g) ← g.introNP needs.size
  let (_, g) ← g.introN 2 [`Q, `ends]
  let saved ← m.back.get
  let through := m.through.insert name
  let ends ← follow r { m with through } none g 4000
  m.back.set saved
  -- The end of each path: the goal, the inputs and the results.
  let mut paths : Array (MVarId × Array Expr) := #[]
  for g in ends do
    paths := paths.push <| ← g.withContext do
      let some made := (← instantiateMVars (← g.getType)).getAppArgs.back? | throwError "no result"
      let types := outTypes.size
      let args := made.getAppArgs
      let rs := (← (outShapes.zip args[args.size - types:].toArray).mapM fun (s, e) => s.split e).flatten
      let rs ← rs.mapM fun e => return (← instantiateMVars e)
      let (h, p) ← later `ends
      let .forallE _ need _ _ ← instantiateForall p rs | throwError "no result"
      let n ← mkFreshExprSyntheticOpaqueMVar need
      g.assign (mkApp (mkAppN h rs) n)
      return (n.mvarId!, need.getAppArgs)
  let mut facts : Array Expr := #[]
  let abstract' (f : Array Expr → Array Expr → MetaM Expr) : MetaM Expr :=
    withLocalDeclsDND decls fun xs => withLocalDeclsDND outDecls fun rs => do mkLambdaFVars (xs ++ rs) (← f (all xs) rs)
  let everywhere (p : Expr) : TacticM Bool := do
    for (g, vs) in paths do
      let known ← g.withContext <| fact? r (p.beta vs)
      if known.isNone then return false
    return true
  let keep (f : Array Expr → Array Expr → MetaM Expr) : StateT (Array Expr) TacticM Bool := do
    let p ← abstract' f
    if (← get).contains p then return true
    if ← everywhere p then
      modify (·.push p)
      return true
    return false
  let guards : Array (Option (Nat × Expr)) := #[none] ++ (Array.range outs.size).flatMap fun i =>
    if outs[i]!.type.isConstOf ``Bool then #[some (i, mkConst ``false), some (i, mkConst ``true)]
    else if isErrorKind outs[i]! then #[some (i, mkApp2 (mkConst ``BitVec.ofNat) outs[i]!.type.appArg! (mkNatLit 0))] else #[]
  let zero (l : Leaf) (e : Expr) : MetaM Expr := do
    if l.type.isConstOf ``Bool then mkEq e (mkConst ``false) else mkEq e (← mkNumeral l.type 0)
  let find : StateT (Array Expr) TacticM Unit := do
    -- The same field of a struct before and after.
    let mut same : Array (Nat × Nat) := #[]
    for j in [0:outs.size] do
      for i in [0:leaves.size] do
        if outs[j]!.owner == leaves[i]!.owner && outs[j]!.field == leaves[i]!.field && !outs[j]!.direct && outs[j]!.type == leaves[i]!.type then
          same := same.push (i, j)
          let is ← keep fun xs rs => mkEq rs[j]! xs[i]!
          if !is && outs[j]!.type.isAppOf ``List then
            discard <| keep fun xs rs => do mkEq (← sizeOfList rs[j]!) (← sizeOfList xs[i]!)
    let ins := pairsOf m.compared shapes
    for (i, l) in pairsOf m.compared outShapes do
      discard <| keep fun _ rs => mkLe (mkIntLit 0) rs[i]!
      discard <| keep fun _ rs => do mkLe rs[i]! (← sizeOfList rs[l]!)
    let lists := (Array.range outs.size).filter fun i => outs[i]!.type.isAppOf ``List && !same.any (·.2 == i)
    for l in lists do
      if let some most := m.most then discard <| keep fun _ rs => do mkLe (← sizeOfList rs[l]!) most
      for i in [0:leaves.size] do
        if isWord leaves[i]! && !isErrorKind leaves[i]! then
          discard <| keep fun xs rs => do mkLe (← sizeOfList rs[l]!) (← sizeOfWord xs[i]!)
        if leaves[i]!.type.isConstOf ``Int && leaves[i]!.direct then
          discard <| keep fun xs rs => do mkLe (← sizeOfList rs[l]!) xs[i]!
    for i in [0:outs.size] do
      if outs[i]!.type.isConstOf ``Int && outs[i]!.direct then discard <| keep fun _ rs => mkLe (mkIntLit 0) rs[i]!
    -- A length or a number that a constant limits, as in `if n > 40 { return errLong }`.
    for i in [0:outs.size] do
      unless lists.contains i || (outs[i]!.type.isConstOf ``Int && outs[i]!.direct) do continue
      let limit : Nat := 4096
      let p ← withLocalDeclD `k (mkConst ``Int) fun k => do
        mkLambdaFVars #[k] (← abstract' fun _ rs => do
          let n ← if lists.contains i then sizeOfList rs[i]! else pure rs[i]!
          mkLe n k)
      let at_ (k : Nat) : Expr := p.beta #[mkIntLit (limit - k)]
      let mut k := limit
      let mut limited := true
      for (g, vs) in paths do
        if limited then
          match ← g.withContext do largest r (fun k => (at_ k).beta vs) k with
          | .ok n => k := min k n
          | .error _ => limited := false
      if limited then modify (·.push (at_ k))
    -- What the caller learns from an error, or from none.
    for guard in guards do
      let given (rs : Array Expr) (p : Expr) : MetaM Expr := do
        let some (i, v) := guard | return p
        let v ← if outs[i]!.type.isConstOf ``Bool then pure v else mkNumeral outs[i]!.type 0
        mkArrow (← mkEq rs[i]! v) p
      if let some (i, v) := guard then
        unless v.isConstOf ``true do
          for j in [0:leaves.size] do
            if (leaves[j]!.type.isConstOf ``Bool && outs[i]!.type.isConstOf ``Bool) || isErrorKind leaves[j]! then
              discard <| keep fun xs rs => do given rs (← zero leaves[j]! xs[j]!)
          for j in [0:outs.size] do
            if j != i && (isErrorKind outs[j]! || (outs[j]!.type.isConstOf ``Bool && outs[i]!.type.isConstOf ``Bool)) then
              discard <| keep fun _ rs => do given rs (← zero outs[j]! rs[j]!)
      -- How far the position moves at least, with the lengths of the results.
      let least (a b : Array Expr → Array Expr → MetaM Expr) : StateT (Array Expr) TacticM Bool := do
        let p ← withLocalDeclD `k (mkConst ``Int) fun k => do
          mkLambdaFVars #[k] (← abstract' fun xs rs => do given rs (← mkLe (mkIntAdd (← a xs rs) k) (← b xs rs)))
        let at_ (k : Nat) : Expr := p.beta #[mkIntLit k]
        let mut k := 256
        for (g, vs) in paths do
          match ← g.withContext do largest r (fun k => (at_ k).beta vs) k with
          | .ok n => k := min k n
          | .error _ => return false
        if k == 256 then return true
        -- Nothing new if it is true without the condition.
        if k > 0 || guard.isNone then modify (·.push (at_ k))
        return true
      for (i, _) in ins do
        for (i', j) in same do
          if i == i' then
            let sizes (ls : Array Nat) (xs rs : Array Expr) : MetaM Expr := do
              ls.foldlM (init := xs[i]!) fun e l => return mkIntAdd e (← sizeOfList rs[l]!)
            let mut found ← least (sizes lists) fun _ rs => return rs[j]!
            if !found && lists.size > 1 then
              for l in lists do if ← least (sizes #[l]) fun _ rs => return rs[j]! then found := true
            if !found || (guard.isSome && !lists.isEmpty) then discard <| least (sizes #[]) fun _ rs => return rs[j]!
      -- A length that is always the same.
      if guard.isSome then
        for l in lists do
          let mut size := none
          for (g, vs) in paths do
            if size.isSome then break
            let rs := vs[vs.size - outs.size:].toArray
            let some (i, v) := guard | continue
            let c := rs[i]!
            if v.isConstOf ``true && !c.isConstOf ``true || v.isConstOf ``false && !c.isConstOf ``false then continue
            size ← g.withContext do return (← r.eval (← sizeOfList rs[l]!)).expr.int?
          if let some n := size then discard <| keep fun _ rs => do given rs (← mkEq (← sizeOfList rs[l]!) (mkIntLit n))
  let (_, found) ← find.run #[]
  facts := found
  trace[vergo.readers] "{name} {constants} {repr needs}: {paths.size} ways, {facts}"
  -- Put it together.
  let whole ← withLocalDeclsDND decls fun xs => withLocalDeclsDND outDecls fun rs => do
    mkLambdaFVars (xs ++ rs) (facts.foldr (fun p q => mkAnd (p.beta (xs ++ rs)) q) (mkConst ``True))
  truth.mvarId!.assign whole
  for (g, vs) in paths do
    g.assign <| ← g.withContext do
      let mut out := mkConst ``True.intro
      for p in facts.reverse do
        let some h ← fact? r (p.beta vs) | throwError "a lost fact"
        out ← mkAppM ``And.intro #[← mkExpectedTypeHint h (p.beta vs), out]
      return out
  let type ← statement facts id
  let proof ← withLocalDeclsDND decls fun xs => do
    let hs ← needs.mapM (·.fact (all xs) (m.most.getD (mkIntLit 0)))
    withLocalDeclsDND (hs.mapIdx fun i h => (Name.mkSimple s!"h{i}", h)) fun hs => withLocalDeclD `Q predicate fun Q => do
      let k ← withLocalDeclsDND outDecls fun rs => do
        let mut out := mkApp Q (resultOf rs)
        for p in facts.reverse do out ← mkArrow (p.beta (xs ++ rs)).headBeta out
        mkForallFVars rs out
      withLocalDeclD `k k fun k => do
        let k' ← withLocalDeclsDND outDecls fun rs => withLocalDeclD `h (whole.beta (xs ++ rs)) fun h => do
          let mut parts := #[]
          let mut h' := h
          for _ in facts do
            parts := parts.push (← mkAppM ``And.left #[h'])
            h' ← mkAppM ``And.right #[h']
          mkLambdaFVars (rs ++ #[h]) (mkAppN k (rs ++ parts))
        mkLambdaFVars (xs ++ hs ++ #[Q, k]) (mkApp (mkAppN main (xs ++ hs ++ #[Q])) k')
  let proof ← instantiateMVars proof
  if proof.hasExprMVar then throwError "an open summary"
  let proof ← mkAuxTheorem type proof
  return { constants, needs, proof }

end

/-- The greatest length that the inputs of a rule can have, if it is known. -/
def lengthLimit : MetaM (Option Expr) := do
  for d in ← factsOf do
    let (``LE.le, #[_, _, n, most]) := (← instantiateMVars d.type).getAppFnArgs | continue
    let (``Nat.cast, #[_, _, size]) := n.getAppFnArgs | continue
    if size.isAppOf ``List.length && most.int?.isSome then return some most
  return none

/-- Prove the goal `Holds Q code` for a whole rule. -/
def rule (r : Rules) (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let (_, _, run) ← codeOf g
  let some name := run.getUsedConstants.find? (·.getString! == "implementation") | throwError "no code"
  let through ← onlyCalls name {}
  let functions ← IO.mkRef {}
  let compared ← comparedBy name functions {}
  -- Without a function to sum up, going through all of the code is better.
  if compared.isEmpty || !(← (← functions.get).toList.anyM fun f => do return (← hasLoop f) || (!through.contains f && (← isLarge f))) then
    throwError "no readers"
  let m : Memory := {
    summaries := ← IO.mkRef {}, names := ← IO.mkRef {}, codes := ← IO.mkRef {}, back := ← IO.mkRef #[], asked := ← IO.mkRef #[]
    compared, most := ← lengthLimit, through }
  for g in ← follow r m none g 4000 do
    let g ← g.replaceTargetDefEq (← instantiateMVars (← g.getType)).headBeta
    setGoals [g]
    try
      evalTactic (← `(tactic| first | with_reducible rfl | last_step))
      Tactic.done
    catch _ => throwError "the results matter: {g}"
  return []

/-- Prove a rule about code that reads a message. -/
elab "run_readers " "[" lemmas:Lean.Parser.Tactic.simpLemma,* "]" : tactic => withMainContext <| Tactic.withoutRecover do
  let (code, values, aboutBytes) ← prepare lemmas.getElems
  if (← getMainTarget).isAppOf ``Exists then evalTactic (← `(tactic| refine Holds.exists ?_))
  else
    let some (α, x, y) := (← instantiateMVars (← getMainTarget)).eq? | throwError "no code"
    let g ← getMainGoal
    let Q ← withLocalDeclD `z α fun z => do mkLambdaFVars #[z] (← mkEq z y)
    let next ← mkFreshExprSyntheticOpaqueMVar (goal α Q (mkLambda `f .default (mkConst ``Nat) x))
    g.assign (mkApp4 (mkConst ``Holds.now) α Q x next)
    setGoals [next.mvarId!]
  let parts := lemmasOf (← `(tactic| simp only [List.take_length, List.drop_length]))
  attempt code (values ++ aboutBytes ++ parts) 200000 (some 2000000) fun r g => tryCatchRuntimeEx (rule r g) fun e => do
    if ← isTracingEnabledFor `vergo.readers then IO.eprintln s!"{← e.toMessageData.toString}"
    throw e

end RuleReaders
