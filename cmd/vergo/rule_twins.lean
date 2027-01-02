import RuleInside

/-! Rules that give a text and a changed copy of it to the same function.

The command `twin_rule` writes a shorter model of such a rule, and proves that the
rule is true if the shorter one is. In the shorter model
* a loop that changes a copy of a text byte by byte is `map g`,
* a function that only compares bytes with constants does the same for the text and
  for its copy, if `g` does not change the results of these comparisons,
* a function that runs deep inside the rule on its inputs runs only once,
* a loop does not calculate the same number twice, and
* code that no byte gets to is gone.

What is left is mostly about numbers, and `inside_rule` can prove it. Nothing here
is assumed: each new function comes with a theorem that it returns the same. -/

register_option vergo.show_twins : Bool := { defValue := false, descr := "whether `twin_rule` says why it fails" }

namespace RuleTwins
open Lean Meta Elab Command RuleLoop

local notation "Byte" => BitVec 8

/-! ### What the code does with a changed copy -/

theorem map_read (g : Byte → Byte) (zero : g 0 = 0) (l : List Byte) (i : Nat) : ((l.map g)[i]?).getD 0 = g ((l[i]?).getD 0) := by
  rw [List.getElem?_map]; cases l[i]? with
  | none => exact zero.symm
  | some x => rfl
theorem map_take (g : Byte → Byte) (l : List Byte) (n : Nat) : (l.map g).take n = (l.take n).map g := List.map_take.symm
theorem map_drop (g : Byte → Byte) (l : List Byte) (n : Nat) : (l.map g).drop n = (l.drop n).map g := List.map_drop.symm
theorem map_nil (g : Byte → Byte) (l : List Byte) : (l.map g = []) = (l = []) := propext List.map_eq_nil_iff
theorem map_one (g : Byte → Byte) (c : Byte) (h : ∀ x, g x = c ↔ x = c) (l : List Byte) : (l.map g = [c]) = (l = [c]) := by
  match l with
  | [] => simp
  | [x] => simpa using h x
  | _ :: _ :: _ => simp
theorem length_int {α : Type} (l : List α) : ((l.length : Int)).toNat = l.length := Int.toNat_natCast _

/-! ### Following the branches -/

theorem ite_yes {α : Type} {c : Prop} [Decidable c] {a b x : α} (h : c) (e : a = x) : ite c a b = x := by rw [if_pos h, e]
theorem ite_no {α : Type} {c : Prop} [Decidable c] {a b x : α} (h : ¬ c) (e : b = x) : ite c a b = x := by rw [if_neg h, e]
theorem ite_both {α : Type} {c : Prop} {d d' : Decidable c} {a b x y : α} (h : c → a = x) (k : ¬ c → b = y) : @ite α c d a b = @ite α c d' x y := by
  by_cases q : c
  · rw [if_pos q, if_pos q, h q]
  · rw [if_neg q, if_neg q, k q]
theorem ite_same {α : Type} {c : Prop} [Decidable c] {a b x : α} (h : c → a = x) (k : ¬ c → b = x) : ite c a b = x := by
  by_cases q : c
  · rw [if_pos q, h q]
  · rw [if_neg q, k q]
theorem back_ite {α γ : Type} {F : α → γ} {c : Prop} {d d' : Decidable c} {a b : γ} {a' b' : α} (h : a = F a') (k : b = F b') :
    @ite γ c d a b = F (@ite α c d' a' b') := by
  by_cases q : c
  · rw [if_pos q, if_pos q, h]
  · rw [if_neg q, if_neg q, k]
/-! ### A loop that changes each byte -/

theorem copy_start (g : Byte → Byte) (s : List Byte) : s = (s.take 0).map g ++ s.drop 0 := by simp
theorem copy_end (g : Byte → Byte) (s : List Byte) (n : Nat) (h : s.length ≤ n) : (s.take n).map g ++ s.drop n = s.map g := by
  rw [List.take_of_length_le h, List.drop_eq_nil_of_le h, List.append_nil]
theorem copy_length (g : Byte → Byte) (s : List Byte) (n : Nat) : ((s.take n).map g ++ s.drop n).length = s.length := by simp; omega
theorem copy_read (g : Byte → Byte) (s : List Byte) (n : Nat) (h : n < s.length) : (((s.take n).map g ++ s.drop n)[n]?).getD 0 = s[n] := by
  rw [List.getElem?_append_right (by simp; omega)]
  simp [Nat.min_eq_left (Nat.le_of_lt h), List.getElem?_eq_getElem h]
theorem copy_next (g : Byte → Byte) (s : List Byte) (n : Nat) (h : n < s.length) :
    ((s.take n).map g ++ s.drop n).set n (g ((((s.take n).map g ++ s.drop n)[n]?).getD 0)) = (s.take (n + 1)).map g ++ s.drop (n + 1) := by
  rw [copy_read g s n h, List.set_append_right _ _ (by simp; omega)]
  have e : n - ((s.take n).map g).length = 0 := by simp; omega
  rw [e, List.drop_eq_getElem_cons h, List.set_cons_zero, List.take_succ_eq_append_getElem h, List.map_append, List.append_assoc]
  rfl
theorem set_same (l : List Byte) (n : Nat) (x : Byte) (h : x = (l[n]?).getD 0) : l = l.set n x := by
  subst h
  by_cases c : n < l.length
  · rw [List.getElem?_eq_getElem c]; simp
  · rw [List.set_eq_of_length_le (by omega)]

/-! ### Finding out what a model does -/

/-- Stands for an argument that is not known. -/
opaque unknown : Nat

def last (n : Name) : String := match n with | .str _ s => s | _ => ""

def isCall (e : Expr) : Bool := match e.getAppFn.constName? with
  | some n => last n == "implementation" && e.getAppNumArgs > 0
  | none => false

def bytes : Expr := mkApp (mkConst ``List [0]) (mkApp (mkConst ``BitVec) (toExpr (8 : Nat)))

/-- Check a closed statement by trying all bytes. -/
def decided? (p : Expr) : MetaM (Option Expr) := do
  try
    let d ← synthInstance (mkApp (mkConst ``Decidable) p)
    let b := mkApp2 (mkConst ``Decidable.decide) p d
    if (← unsafe evalExpr Bool (mkConst ``Bool) b) then
      return some (← mkDecideProof p)
    return none
  catch _ => return none

/-- The place in a text that `e` reads. -/
def readsByte (e : Expr) : Bool := e.isAppOfArity ``Option.getD 3 && (e.getArg! 0).isAppOfArity ``BitVec 1 &&
  (e.getArg! 1).isAppOf ``GetElem?.getElem?

/-- The parts of `e` that read a byte, without the parts of those. -/
partial def readsIn (e : Expr) (out : Array Expr := #[]) : Array Expr :=
  if readsByte e then (if out.contains e then out else out.push e) else match e with
  | .app f a => readsIn a (readsIn f out)
  | .lam _ t b _ => readsIn b (readsIn t out)
  | .mdata _ e => readsIn e out
  | _ => out

def compared (e : Expr) : Option (Expr × Expr) := match e.getAppFnArgs with
  | (``Eq, #[_, a, b]) | (``Ne, #[_, a, b]) | (``LE.le, #[_, _, a, b]) | (``GE.ge, #[_, _, a, b])
  | (``LT.lt, #[_, _, a, b]) | (``GT.gt, #[_, _, a, b]) => some (a, b)
  | _ => none

/-- Comparisons of `g c` with a constant that say the same about `c`. -/
def sameTests (maps : Array Name) (e : Expr) : MetaM (Array Expr) := do
  let mut seen : Array Expr := #[]
  let mut out := #[]
  for g in maps do
    let found ← IO.mkRef (#[] : Array Expr)
    e.forEach fun p => do
      if let some (a, b) := compared p then
        for (x, c) in #[(a, b), (b, a)] do
          if x.isAppOfArity g 1 && !c.hasFVar && !c.hasLooseBVars then
            found.modify (·.push (p.replace fun y => if y == x then some (mkApp (mkConst g) (.bvar 0)) else none))
          -- A text that is compared with one of a single byte.
          if x.isAppOfArity ``List.map 4 && x.getArg! 2 == mkConst g && c.isAppOfArity ``List.cons 3 && c.appArg!.isAppOf ``List.nil then
            found.modify (·.push (mkApp3 (mkConst ``Eq [1]) c.appFn!.appFn!.appArg! (mkApp (mkConst g) (.bvar 0)) c.appFn!.appArg!))
    for p in ← found.get do
      if seen.contains p then continue
      seen := seen.push p
      let bare := p.replace fun y => if y.isAppOfArity g 1 then some y.appArg! else none
      let byte := mkApp (mkConst ``BitVec) (toExpr (8 : Nat))
      let all := Expr.forallE `c byte (mkApp2 (mkConst ``Iff) p bare) .default
      let some h ← decided? all | continue
      let ext := Expr.lam `c byte (mkApp3 (mkConst ``propext) p bare (.app h (.bvar 0))) .default
      out := out.push (← mkExpectedTypeHint ext (.forallE `c byte (mkApp3 (mkConst ``Eq [1]) (.sort 0) p bare) .default))
      if let some (_, c) := p.eq? |>.map (fun (_, a, b) => (a, b)) then
        if !c.hasLooseBVars then out := out.push (← mkAppM ``map_one #[mkConst g, c, h])
  return out

/-! ### Simpler code -/

def simplify (maps : Array Name) (known more : Array Expr) (e : Expr) : MetaM (Expr × Expr) := do
  let mut thms : SimpTheorems := {}
  for n in #[``map_take, ``map_drop, ``map_nil, ``length_int, `RuleTwins.bind_done, ``List.length_map, ``List.take_length, ``List.map_map] do thms ← thms.addConst n
  let mut i := 0
  for g in maps do
    let zero ← mkEqRefl (toExpr (0 : Byte))
    let h ← mkAppM ``map_read #[mkConst g, zero]
    thms ← thms.add (.other (.mkSimple s!"r{i}")) #[] h
    i := i + 1
  for h in known ++ more do
    thms ← thms.add (.other (.mkSimple s!"k{i}")) #[] h
    i := i + 1
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simp e ctx
  return (← instantiateMVars r.expr, ← instantiateMVars (← r.getProof))

/-- The branches of `e` that an input can get to. `path` has the conditions so far. -/
partial def prune (path : Array (Expr × Bool × Expr)) (e : Expr) : MetaM (Expr × Expr) := do
  let e := e.consumeMData.headBeta
  match e.getAppFnArgs with
  | (``ite, #[α, c, d, a, b]) =>
    if let some (v, h) ← implied? c then
      let (x, p) ← prune path (if v then a else b)
      return (x, mkAppN (mkConst (if v then ``ite_yes else ``ite_no) ) (if v then #[α, c, d, a, b, x, h, p] else #[α, c, d, a, b, x, h, p]))
    let d' ← synthInstance (mkApp (mkConst ``Decidable) c)
    let (x, p) ← withLocalDeclD `yes c fun h => do
      let (x, p) ← prune (path.push (c, true, h)) a
      return (x, ← mkLambdaFVars #[h] p)
    let (y, q) ← withLocalDeclD `no (mkNot c) fun h => do
      let (y, q) ← prune (path.push (c, false, h)) b
      return (y, ← mkLambdaFVars #[h] q)
    if x == y then return (x, mkAppN (mkConst ``ite_same) #[α, c, d, a, b, x, p, q])
    return (mkAppN (mkConst ``ite [1]) #[α, c, d', x, y], mkAppN (mkConst ``ite_both) #[α, c, d, d', a, b, x, y, p, q])
  | (`Vergo.Run.bind, #[α, β, r, k, p, x]) =>
    let (k', h) ← withLocalDeclD `bound α fun v => do
      let (y, h) ← prune path (k.beta #[v])
      return (← mkLambdaFVars #[v] y, ← mkLambdaFVars #[v] h)
    return (mkAppN e.getAppFn #[α, β, r, k', p, x], mkAppN (mkConst `RuleTwins.bind_both) #[α, β, r, k, k', p, x, h])
  | _ => return (e, ← mkEqRefl e)
where
  implied? (c : Expr) : MetaM (Option (Bool × Expr)) := do
    for (p, v, h) in path do if p == c then return some (v, h)
    if c.isConstOf ``True then return some (true, mkConst ``trivial)
    if c.isConstOf ``False then return some (false, mkConst ``not_false)
    if let (``Ne, #[t, a, b]) := c.getAppFnArgs then
      if a == b then return some (false, ← withLocalDeclD `h c fun h => do mkLambdaFVars #[h] (.app h (mkApp2 (mkConst ``Eq.refl [1]) t a)))
    if let (``Eq, #[t, a, b]) := c.getAppFnArgs then
      if a == b then return some (true, mkApp2 (mkConst ``Eq.refl [1]) t a)
    let #[x] := readsIn c | return none
    let byte ← inferType x
    unless (byte.appArg!).nat? == some 8 || byte.appArg! == toExpr (8 : Nat) do return none
    let on (v : Expr) (e : Expr) : Expr := e.replace fun y => if y == x then some v else none
    let only (e : Expr) : Bool := !(on (mkConst ``True) e).hasFVar
    unless only c do return none
    let mine := path.filter fun (p, _, _) => readsIn p == #[x] && only p
    for v in [true, false] do
      let goal := if v then c else mkNot c
      let all ← withLocalDeclD `c byte fun y => do
        let whole ← mine.foldrM (fun (p, v, _) g => mkArrow (on y (if v then p else mkNot p)) g) (on y goal)
        mkForallFVars #[y] whole
      if let some h ← decided? all then return some (v, mkAppN h (#[x] ++ mine.map (·.2.2)))
    return none

/-- The calls in `e`. -/
def callsIn (e : Expr) : MetaM (Array Expr) := do
  let out ← IO.mkRef (#[] : Array Expr)
  e.forEach fun x => do if isCall x then unless (← out.get).contains x do out.modify (·.push x)
  out.get

def stripMaps (maps : Array Name) (e : Expr) : Expr := e.replace fun x =>
  if x.isAppOfArity ``List.map 4 && maps.any (mkConst · == x.getArg! 2) then some x.appArg! else none

/-! ### New functions -/

/-- What is known about calls. `Vergo.Run` is part of each model and not known here. -/
def aboutCalls : Array String := #[
  "theorem _root_.RuleTwins.bind_done {α β : Type} (x : α) (k : α → β) (p e : β) : Vergo.Run.bind (.done x) k p e = k x := rfl",
  "theorem _root_.RuleTwins.from_done {α β : Type} {r : Vergo.Run α} {k : α → β} {p e y : β} (h : Vergo.Run.bind r k p e = y) (hp : p ≠ y) (he : e ≠ y) :
    ∃ x, r = .done x ∧ k x = y := by
  cases r with
  | done x => exact ⟨x, rfl, h⟩
  | panic => exact absurd h hp
  | exhausted => exact absurd h he",
  "theorem _root_.RuleTwins.bind_both {α β : Type} {r : Vergo.Run α} {k k' : α → β} {p e : β} (h : ∀ x, k x = k' x) : Vergo.Run.bind r k p e = Vergo.Run.bind r k' p e := by
  rw [funext h]",
  "theorem _root_.RuleTwins.back_bind {α β γ : Type} {F : β → γ} {r : Vergo.Run α} {k : α → γ} {k' : α → β} {p e : γ} {p' e' : β} (h : ∀ x, k x = F (k' x)) (hp : p = F p') (he : e = F e') :
    Vergo.Run.bind r k p e = F (Vergo.Run.bind r k' p' e') := by
  cases r with
  | done x => exact h x
  | panic => exact hp
  | exhausted => exact he"]

/-- The types of the arguments of a function. -/
def arrowTypes (n : Name) : MetaM (Array Expr) := do
  forallTelescope (← getConstInfo n).type fun xs _ => xs.mapM inferType

/-- A new function. With the variables `ctx` and for all `zs`, `old args` returns the same as `new params`. -/
structure Twin where
  old : Name
  /-- The arguments with the numbers of `zs` in their place. -/
  args : Array Expr
  ctx : Array Expr
  new : Name
  /-- These can have globals, and the numbers of `zs`. -/
  params : Array Expr
  /-- The first state and a pass, as functions of `zs` and the state. -/
  entry : Expr
  step : Expr
  thm : Option Name
  deriving Inhabited

/-- `e` without the proofs that its conditions are decidable, to compare code. -/
partial def bare (e : Expr) : Expr := e.replace fun
  | .mdata _ x => some (bare x)
  | x => if x.isAppOfArity ``ite 5 then
      some (mkAppN x.getAppFn #[x.getArg! 0, bare (x.getArg! 1), mkConst ``True, bare (x.getArg! 3), bare (x.getArg! 4)]) else none

structure Env where
  maps : Array Name
  /-- The inputs and the results that are the same everywhere. -/
  globals : Array Expr
  /-- These, the fuel, and what is known about them. -/
  ctx : Array Expr
  known : Array Expr
  budget : Expr

structure Made where
  twins : Array Twin := #[]
  /-- The functions that read the results of settled calls, and what they read. -/
  reads : Array (Twin × Expr) := #[]
  /-- The theorem for a function that only repeats one in `reads`. -/
  copies : Array (Twin × Option Expr) := #[]
  count : Nat := 0

abbrev TwinM := StateRefT Made MetaM

def runText (text : String) : MetaM Unit := do
  match Parser.runParserCategory (← getEnv) `command text with
  | .ok stx => liftCommandElabM do
    let before := (← get).messages
    modify fun s => { s with messages := {} }
    -- Otherwise an error in a proof would only show up later.
    withScope (fun s => { s with opts := s.opts.setBool `Elab.async false, currNamespace := .anonymous }) <| elabCommand stx
    let now := (← get).messages
    modify fun s => { s with messages := before }
    if now.hasErrors then
      throwError "{text}\n{← now.toList.mapM (·.data.toString)}"
  | .error e => throwError "{e}\n{text}"

def define (name : Name) (value : Expr) : MetaM Unit := do
  let value ← instantiateMVars value
  addAndCompile (.defnDecl { name, levelParams := [], type := ← inferType value, value, hints := .regular 1, safety := .safe })

def prove (name : Name) (type value : Expr) : MetaM Unit := do
  if (← instantiateMVars value).hasFVar then throwError "{name} depends on a local variable"
  addDecl (.thmDecl { name, levelParams := [], type := ← instantiateMVars type, value := ← instantiateMVars value })

/-- Prove `type` with the tactics in `text`. -/
def proveBy (name : Name) (type : Expr) (text : String) : MetaM Unit := do
  let .ok stx := Parser.runParserCategory (← getEnv) `term s!"by\n{text}" | throwError "cannot parse {text}"
  let type ← instantiateMVars type
  let value ← (Term.withSynthesize <| Term.withoutErrToSorry <| Term.elabTermEnsuringType stx type).run'
  let value ← instantiateMVars value
  if value.hasSorry || value.hasMVar then throwError "no proof of {name}"
  prove name type value

def nameOf (e : Expr) : MetaM String := return toString (← e.fvarId!.getUserName)
def namesOf (es : Array Expr) : MetaM String := return " ".intercalate (← es.toList.mapM nameOf)
def binders (es : Array Expr) : MetaM String := do
  return " ".intercalate (← es.toList.mapM fun e => return s!"({← nameOf e} : {← ppExpr (← inferType e)})")

def chain (p q : Expr) : MetaM Expr := mkEqTrans p q

/-- `e = back e'`, where the two only differ in the states that come next. -/
partial def backed (back e e' : Expr) : MetaM Expr := do
  let α ← inferType e'
  let γ ← inferType e
  match e.getAppFnArgs, e'.getAppFnArgs with
  | (``ite, #[_, c, d, a, b]), (``ite, #[_, _, d', a', b']) =>
    return mkAppN (mkConst ``back_ite) #[α, γ, back, c, d, d', a, b, a', b', ← backed back a a', ← backed back b b']
  | (`Vergo.Run.bind, #[β, _, r, k, p, x]), (`Vergo.Run.bind, #[_, _, _, k', p', x']) =>
    let h ← withLocalDeclD `bound β fun v => do mkLambdaFVars #[v] (← backed back (k.beta #[v]) (k'.beta #[v]))
    return mkAppN (mkConst `RuleTwins.back_bind) #[β, α, γ, back, r, k, k', p, x, p', x', h, ← backed back p p', ← backed back x x']
  | _, _ => mkExpectedTypeHint (← mkEqRefl e) (← mkEq e (.app back e'))

/-- The states that come next in `e`. -/
def nextIn (next : Name) (n : Nat) (e : Expr) : MetaM (Array (Array Expr)) := do
  let out ← IO.mkRef (#[] : Array (Array Expr))
  e.forEach fun x => do if x.isAppOfArity next n then out.modify (·.push x.getAppArgs)
  out.get

/-- The arguments of `call` that are not global, and all arguments with the numbers of these in their place. -/
def patternOf (env : Env) (call : Expr) : Array Expr × Array Expr := Id.run do
  let mut zs : Array Expr := #[]
  let mut pattern := #[]
  for a in call.getAppArgs.pop do
    let (body, wrap) := if a.isAppOfArity ``List.map 4 && env.maps.any (mkConst · == a.getArg! 2) then (a.appArg!, fun x => mkApp a.appFn! x) else (a, id)
    if env.globals.contains body then pattern := pattern.push a; continue
    let i := (zs.idxOf? body).getD zs.size
    if i == zs.size then zs := zs.push body
    pattern := pattern.push (wrap (.bvar i))
  return (zs, pattern)

/-- The calls in `e` with the functions that read their results. -/
def readsOf (e : Expr) : MetaM (Array (Expr × Expr)) := do
  let out ← IO.mkRef (#[] : Array (Expr × Expr))
  e.forEach fun x => do
    if x.isApp && x.appFn!.isConst && isCall x.appArg! then unless (← out.get).contains (x.appArg!, x.appFn!) do out.modify (·.push (x.appArg!, x.appFn!))
  out.get

/-- The type of what a function returns. -/
def stepOf (n : Name) : MetaM Name := do
  forallTelescope (← getConstInfo n).type fun _ r => return r.getAppFn.constName!

mutual

partial def normal (env : Env) (e : Expr) (calls := true) : TwinM (Expr × Expr) := do
  let mut e := e
  let mut proof ← mkEqRefl e
  let mut thms : Array Expr := #[]
  for _ in [0:10] do
    let (e', p) ← simplify env.maps env.known thms e
    proof ← chain proof p
    e := e'
    let mut more := #[]
    for t in ← sameTests env.maps e do more := more.push t
    let mut new := #[]
    let isNew (thms : Array Expr) (t : Expr) : MetaM Bool := do
      let type ← inferType t
      return !(← thms.anyM fun u => return (← inferType u) == type)
    for t in more do if ← isNew thms t then new := new.push t
    -- The arguments of calls that wait for another result can still change.
    if calls then
      let found ← callsIn e
      for group in #[found.filter (!·.hasLooseBVars), found.filter (·.hasLooseBVars)] do
        if !new.isEmpty then break
        for c in group do
          if let some t ← twinOf env c then if ← isNew (thms ++ new) t then new := new.push t
        -- Calls of a function that is twice in the model.
        for (c, read) in ← readsOf e do
          unless group.contains c && new.isEmpty do continue
          if let some t ← copyOf env c read then if ← isNew (thms ++ new) t then new := new.push t
    if new.isEmpty then break
    thms := thms ++ new
  let (e', p) ← prune #[] e
  return (e', ← chain proof p)

/-- A theorem that a simpler function returns the same as `call`, if there is one. -/
partial def twinOf (env : Env) (call : Expr) : TwinM (Option Expr) := do
  let args := call.getAppArgs
  unless args.back! == env.budget do return none
  let old := call.getAppFn.constName!
  let (_, pattern) := patternOf env call
  let twin ← twinFor env old pattern
  let some thm := twin.thm | return none
  return some (mkAppN (mkConst thm) twin.ctx)

/-- If another function with the same code ran before, a theorem that `read call` is what that one returns. -/
partial def copyOf (env : Env) (call read : Expr) : TwinM (Option Expr) := do
  let some twin ← settled? env call | return none
  if let some (_, h) := (← get).copies.find? fun (t, _) => t.old == twin.old && t.args == twin.args then return h
  let Step ← stepOf twin.old
  let mut found := none
  for (t, r) in (← get).reads do
      if found.isNone && t.old != twin.old && t.args == twin.args then
        let S ← stepOf t.old
        let named (e : Expr) : Expr := e.replace fun
          | .const n us => if Step.isPrefixOf n then some (.const (n.replacePrefix Step S) us) else none
          | _ => none
        if S != Step && named twin.step == t.step && named twin.entry == t.entry && (← ctorTypes (Step ++ `next)) == (← ctorTypes (S ++ `next)) &&
          (← ctorTypes (Step ++ `done)) == (← ctorTypes (S ++ `done)) then found := some (t, r)
  let result ← match found with
    | none => modify fun s => { s with reads := s.reads.push (twin, read) }; pure none
    | some (t, r) => return some (← makeCopy env twin read t r)
  modify fun s => { s with copies := s.copies.push (twin, result) }
  return result

/-- What is known about a call that has no simpler one. -/
partial def settled? (env : Env) (call : Expr) : TwinM (Option Twin) := do
  let ns := call.getAppFn.constName!.getPrefix
  unless (← getEnv).contains (ns ++ `run) do return none
  let (_, pattern) := patternOf env call
  let some t := (← get).twins.find? fun t => t.old == call.getAppFn.constName! && t.args == pattern | return none
  return if t.thm.isNone then some t else none

partial def makeCopy (env : Env) (twin : Twin) (read : Expr) (to : Twin) (read' : Expr) : TwinM Expr := do
  let name ← modifyGet fun s => (Name.mkSimple s!"Twin{s.count}", { s with count := s.count + 1 })
  let (ns, ns') := (twin.old.getPrefix, to.old.getPrefix)
  let (Step, Step') := (← stepOf twin.old, ← stepOf to.old)
  let fields ← ctorTypes (Step ++ `next)
  let results ← ctorTypes (Step ++ `done)
  let arg (s : String) (n : Nat) : String := "".intercalate ((List.range n).map fun i => s!" {s}{i}")
  let (next, done) := (arg "s" fields.size, arg "r" results.size)
  runText s!"def {name}.back : {Step} → {Step'}\n  | .next{next} => .next{next}\n  | .done{done} => .done{done}\n  | .invalid => .invalid\n  | .panic => .panic\n  | .exhausted => .exhausted"
  let back := mkConst (name ++ `back)
  let b := env.budget
  let types ← arrowTypes twin.old
  let n := twin.args.foldl (fun n a => max n a.looseBVarRange) 0
  let mut zTypes := #[]
  for i in [0:n] do
    let some j := twin.args.findIdx? (· == .bvar i) | throwError "no type"
    zTypes := zTypes.push types[j]!
  withLocalDeclsDND (zTypes.mapIdx fun i t => (Name.mkSimple s!"z{i}", t)) fun zs => do
  withLocalDeclsDND (fields.mapIdx fun i t => (Name.mkSimple s!"s{i}", t)) fun ss => do
    let all (xs : Array Expr) (p : Expr) : MetaM Expr := mkForallFVars (env.ctx ++ zs ++ xs) p
    let call (ns : Name) (t : Twin) (f : Name) (more : Nat) (fuel : Bool := false) : MetaM Expr := do
      let args := t.args.map (·.instantiate zs)
      let size := (← arrowTypes (ns ++ f)).size
      return mkAppN (mkConst (ns ++ f)) (if fuel || size > args.size + more then args.push b else args)
    for (f, xs) in #[(`entry, #[]), (`step, ss)] do
      let (x, y) := (mkAppN (← call ns twin f xs.size) xs, mkAppN (← call ns' to f xs.size) xs)
      let open_ (e : Expr) : MetaM Expr := return ((← getConstInfoDefn e.getAppFn.constName!).value.beta e.getAppArgs)
      let h ← backed back (← open_ y) (← open_ x)
      prove (name ++ f.appendAfter "_eq") (← all xs (← mkEq y (.app back x))) (← mkLambdaFVars (env.ctx ++ zs ++ xs) h)
    let (r, r') := (← call ns twin `run (fields.size + 1), ← call ns' to `run (fields.size + 1))
    let type ← withLocalDeclD `k (mkConst ``Nat) fun k => do
      all #[k] (← mkForallFVars ss (← mkEq (mkAppN r' (#[k] ++ ss)) (.app back (mkAppN r (#[k] ++ ss)))))
    let vars ← namesOf (env.ctx ++ zs)
    let states ← namesOf ss
    let unders := " ".intercalate (ss.toList.map fun _ => "_")
    proveBy (name ++ `run_eq) type s!"  intro {vars} k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro {states}
    have h := {name}.step_eq {vars} {states}
    simp only [{ns}.run, {ns'}.run]
    rw [h]
    generalize {ns}.step {" ".intercalate (← (← call ns twin `step fields.size).getAppArgs.toList.mapM (nameOf ·))} {states} = v
    cases v <;> first | rfl | exact ih {unders}"
    let (i, i') := (← call ns twin `implementation 0 true, ← call ns' to `implementation 0 true)
    let type ← all #[] (← mkEq (.app read i) (.app read' i'))
    proveBy (name ++ `same) type s!"  intro {vars}
  simp only [{ns}.implementation, {ns'}.implementation]
  rw [{name}.entry_eq {vars}]
  generalize {ns}.entry {" ".intercalate (← (← call ns twin `entry 0).getAppArgs.toList.mapM (nameOf ·))} = v
  cases v with
  | next{next} =>
    show {read.constName!} ({ns}.run ..) = {read'.constName!} ({ns'}.run ..)
    rw [{name}.run_eq {vars}]
    generalize {ns}.run .. = v
    cases v <;> rfl
  | _ => rfl"
  let h := mkAppN (mkConst (name ++ `same)) env.ctx
  modify fun s => { s with copies := s.copies.push (twin, some h) }
  return h

partial def twinFor (env : Env) (old : Name) (pattern : Array Expr) : TwinM Twin := do
  if let some t := (← get).twins.find? fun t => t.old == old && t.args == pattern then return t
  let n := pattern.foldl (fun n a => max n a.looseBVarRange) 0
  let types ← arrowTypes old
  let mut zTypes := #[]
  for i in [0:n] do
    let some j := pattern.findIdx? (stripMaps env.maps · == .bvar i) | throwError "no type"
    zTypes := zTypes.push types[j]!
  let t ← withLocalDeclsDND (zTypes.mapIdx fun i t => (Name.mkSimple s!"z{i}", t)) fun zs => make env old pattern zs
  modify fun s => { s with twins := s.twins.push t }
  return t

partial def make (env : Env) (old : Name) (pattern : Array Expr) (zs : Array Expr) : TwinM Twin := do
  let inst (e : Expr) := e.instantiate zs
  let args := pattern.map inst
  let b := env.budget
  let ns := old.getPrefix
  let value (n : Name) (xs : Array Expr) : MetaM Expr := return ((← getConstInfoDefn n).value.beta xs)
  let same (entry step : Expr) : Twin := ⟨old, pattern, env.ctx, old, pattern, entry, step, none⟩
  let paramsOf (es : Array Expr) : Array Expr := (env.globals ++ zs).filter fun x => es.any (·.containsFVar x.fvarId!)
  let fresh : TwinM Name := modifyGet fun s => (.mkSimple s!"Twin{s.count}", { s with count := s.count + 1 })
  let closed (ps : Array Expr) := ps.map (·.abstract zs)
  let all (xs : Array Expr) (p : Expr) : MetaM Expr := mkForallFVars (env.ctx ++ zs ++ xs) p
  let proofOf (xs : Array Expr) (p : Expr) : MetaM Expr := mkLambdaFVars (env.ctx ++ zs ++ xs) p
  let env' ← getEnv
  unless env'.contains (ns ++ `run) do
    let e ← value old (args.push b)
    let (e', p) ← normal env e
    let whole := bare (← instantiateMVars (← mkLambdaFVars zs e'))
    if bare e' == bare e then return same whole whole
    let name ← fresh
    let (params, new) ← match (← get).twins.find? fun t => t.old == old && t.entry == whole with
      | some t => pure (t.params.map inst, t.new)
      | none => do
        let params := paramsOf #[e']
        define (name ++ `implementation) (← mkLambdaFVars (params.push b) e')
        pure (params, name ++ `implementation)
    let thm := name ++ `same
    prove thm (← all #[] (← mkEq (mkAppN (mkConst old) (args.push b)) (mkAppN (mkConst new) (params.push b)))) (← proofOf #[] p)
    return ⟨old, pattern, env.ctx, new, closed params, whole, whole, some thm⟩
  let Step := (← inferType (mkAppN (mkConst old) (args.push b))).getAppFn.constName!
  let fields ← ctorTypes (Step ++ `next)
  let arity (n : Name) : MetaM Nat := return (← arrowTypes n).size
  let inner (n : Name) (k : Nat) : MetaM (Array Expr) := return if (← arity n) > args.size + k then args.push b else args
  let (entryArgs, stepArgs) := (← inner (ns ++ `entry) 0, ← inner (ns ++ `step) fields.size)
  let entry ← value (ns ++ `entry) entryArgs
  let (entry', pe) ← normal env entry
  withLocalDeclsDND (fields.mapIdx fun i t => (Name.mkSimple s!"s{i}", t)) fun ss => do
  let stepAt (vs : Array Expr) : MetaM Expr := value (ns ++ `step) (stepArgs ++ vs)
  let step ← stepAt ss
  let (step', _) ← normal env step (calls := false)
  let next := Step ++ `next
  -- Variables that are always equal to an input or to another variable.
  let inits ← nextIn next ss.size entry'
  let steps ← nextIn next ss.size step'
  let mut rep : Array (Option Expr) := ss.map fun _ => none
  if bare entry' != bare entry || bare step' != bare step || stripMaps env.maps (mkAppN (mkConst old) args) != mkAppN (mkConst old) args then
    for j in [0:ss.size] do
      let now := inits.map (·[j]!)
      if now.isEmpty then continue
      if env.globals.contains now[0]! && now.all (· == now[0]!) && steps.all (·[j]! == ss[j]!) then rep := rep.set! j now[0]!
      else
        for i in [0:j] do
          if rep[i]!.isNone && rep[j]!.isNone && fields[i]! == fields[j]! && inits.all fun v => v[i]! == v[j]! then rep := rep.set! j (some ss[i]!)
  let mut body := step'
  let mut ps := default
  let mut done := false
  while !done do
    let vs := ss.mapIdx fun i s => (rep[i]!).getD s
    let (e, p) ← normal env (← stepAt vs)
    body := e
    ps := p
    done := true
    for v in ← nextIn next ss.size e do
      for j in [0:ss.size] do
        if let some r := rep[j]! then
          if v[j]! != r.replaceFVars ss v then
            rep := rep.set! j none
            done := false
  let rep' := rep
  let state := ss.mapIdx fun i s => (rep'[i]!).getD s
  -- The other variables need not change.
  let body' := body.replace fun x => if x.isAppOfArity next ss.size then
    some (mkAppN x.getAppFn (x.getAppArgs.mapIdx fun j v => if rep'[j]!.isSome then ss[j]! else v)) else none
  let wholeEntry := bare (← instantiateMVars (← mkLambdaFVars zs entry'))
  let wholeStep := bare (← instantiateMVars (← mkLambdaFVars (zs ++ ss) body'))
  let plain := rep.all (·.isNone)
  if plain && bare entry' == bare entry && bare body == bare step then return same wholeEntry wholeStep
  -- Perhaps there is such a function already.
  let plainArgs := pattern.map (stripMaps env.maps)
  if plainArgs != pattern then discard <| twinFor env old plainArgs
  let params := paramsOf #[entry', body']
  let found := (← get).twins.find? fun t => t.old == old && t.entry == wholeEntry && t.step == wholeStep
  let name ← fresh
  let stepName := toString Step
  let target : Array Expr × Name × Bool × Bool ← match found with
    | some t => pure (t.params.map inst, t.new.getPrefix, if t.new == old then (decide (entryArgs.size > args.size), decide (stepArgs.size > args.size)) else (true, true))
    | none => do
      define (name ++ `entry) (← mkLambdaFVars (params.push b) entry')
      define (name ++ `step) (← mkLambdaFVars (params.push b ++ ss) body')
      let bs ← binders params
      let names ← namesOf params
      let states := ss.toList.mapIdx fun i _ => s!"a{i}"
      let typesText ← fields.toList.mapM fun t => return s!"({← ppExpr t}) → "
      let wild := "".intercalate (states.map fun _ => ", _")
      runText s!"def {name}.run {bs} (b : Nat) : Nat → {"".intercalate typesText}{stepName}\n  | 0{wild} => .exhausted\n  | f+1, {", ".intercalate states} => match {name}.step {names} b {" ".intercalate states} with\n    | .next {" ".intercalate states} => {name}.run {names} b f {" ".intercalate states}\n    | other => other"
      runText s!"def {name}.implementation {bs} (b : Nat) : {stepName} :=\n  match {name}.entry {names} b with\n  | .next {" ".intercalate states} => {name}.run {names} b b {" ".intercalate states}\n  | other => other"
      pure (params, name, (true, true))
  let (params, new, budgets) := target
  let withFuel (yes : Bool) := if yes then params.push b else params
  let stepText ← ss.toList.mapM (nameOf ·)
  let stateText ← state.toList.mapM (nameOf ·)
  let globals := state.filter fun e => !ss.contains e
  runText s!"def {name}.back {← binders globals} : {stepName} → {stepName}\n  | .next {" ".intercalate stepText} => .next {" ".intercalate stateText}\n  | v => v"
  let back := mkAppN (mkConst (name ++ `back)) globals
  let newEntry := mkAppN (mkConst (new ++ `entry)) (withFuel budgets.1)
  let newStep := mkAppN (mkConst (new ++ `step)) (withFuel budgets.2 ++ ss)
  let he ← chain pe (← backed back entry' entry')
  prove (name ++ `entry_eq) (← all #[] (← mkEq (mkAppN (mkConst (ns ++ `entry)) entryArgs) (.app back newEntry))) (← proofOf #[] he)
  let hs ← chain ps (← backed back body body')
  prove (name ++ `step_eq) (← all ss (← mkEq (mkAppN (mkConst (ns ++ `step)) (stepArgs ++ state)) (.app back newStep))) (← proofOf ss hs)
  let vars ← namesOf (env.ctx ++ zs)
  let states ← namesOf ss
  let type ← withLocalDeclD `k (mkConst ``Nat) fun k => do
    all #[k] (← mkForallFVars ss (← mkEq (mkAppN (mkConst (ns ++ `run)) (stepArgs ++ #[k] ++ state)) (mkAppN (mkConst (new ++ `run)) (withFuel budgets.2 ++ #[k] ++ ss))))
  let unders := " ".intercalate (ss.toList.map fun _ => "_")
  proveBy (name ++ `run_eq) type s!"  intro {vars} k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro {states}
    have h := {name}.step_eq {vars} {states}
    simp only [{ns}.run, {new}.run]
    rw [h]
    generalize {new}.step {← namesOf (withFuel budgets.2)} {states} = v
    cases v <;> first | rfl | exact ih {unders}"
  let type ← all #[] (← mkEq (mkAppN (mkConst old) (args.push b)) (mkAppN (mkConst (new ++ `implementation)) (params.push b)))
  proveBy (name ++ `same) type s!"  intro {vars}
  simp only [{ns}.implementation, {new}.implementation]
  rw [{name}.entry_eq {vars}]
  generalize {new}.entry {← namesOf (withFuel budgets.1)} = v
  cases v <;> first | rfl | exact {name}.run_eq {vars} _ {unders}"
  return ⟨old, pattern, env.ctx, new ++ `implementation, closed params, wholeEntry, wholeStep, some (name ++ `same)⟩

end

/-! ### Rules -/

/-- What a pass writes in place of the byte `x` at `i`, and nothing else. -/
partial def written? (next : Name) (at_ : Nat) (list x e : Expr) : MetaM (Option Expr) := do
  match e.getAppFnArgs with
  | (``ite, #[_, c, d, a, b]) =>
    if c.containsFVar list.fvarId! && readsIn c == #[x] && !((c.replace fun y => if y == x then some (mkConst ``True) else none).hasFVar) then
      let (some a, some b) := (← written? next at_ list x a, ← written? next at_ list x b) | return none
      return some (mkAppN (mkConst ``ite [1]) #[← inferType x, c, d, a, b])
    -- Checks of the place.
    if b.isConst then return ← written? next at_ list x a
    return none
  | (n, args) =>
    unless n == next do return none
    let l := args[at_]!
    if l == list then return some x
    let (``List.set, #[_, l', i, v]) := l.getAppFnArgs | return none
    unless l' == list && x.getArg! 1 == (← mkAppM ``GetElem?.getElem? #[list, i]) do return none
    return some v

/-- If `old` copies its text and changes each byte on its own, the function that does this, and the theorem. -/
def copies? (old : Name) (i : Nat) : MetaM (Option (Name × Name)) := do
  let ns := old.getPrefix
  let fail : MetaM (Option (Name × Name)) := return none
  unless (← getEnv).contains (ns ++ `run) do return ← fail
  let types ← arrowTypes old
  unless types.size == 2 && types[0]! == bytes do return ← fail
  let Step := (← getConstInfo old).type.bindingBody!.bindingBody!.constName!
  let fields ← ctorTypes (Step ++ `next)
  let some at_ := fields.idxOf? bytes | fail
  let some place := fields.idxOf? (mkConst ``Int) | fail
  unless fields.size == 3 && (← ctorTypes (Step ++ `done)) == #[bytes] do return ← fail
  let size := 3 - at_ - place
  unless fields[size]! == mkConst ``Int do return ← fail
  unless (← arrowTypes (ns ++ `step)).size == 4 do return ← fail
  let g := Name.mkSimple s!"Change{i}"
  let ok ← withLocalDeclsDND ((#[bytes] ++ fields).mapIdx fun i t => (Name.mkSimple s!"s{i}", t)) fun vs => do
    let e := (← getConstInfoDefn (ns ++ `step)).value.beta vs
    let (``ite, #[_, _, _, e, _]) := e.getAppFnArgs | return false
    let list := vs[1 + at_]!
    let some x := (readsIn e).find? (·.containsFVar list.fvarId!) | return false
    let some v ← written? (Step ++ `next) at_ list x e | return false
    let body := v.replace fun y => if y == x then some (.bvar 0) else none
    if body.hasFVar then return false
    define g (.lam `c (← inferType x) body .default)
    return true
  unless ok do return ← fail
  let thm := Name.mkSimple s!"Change{i}_copies"
  -- The state in the order of the loop.
  let state (i l n : String) : String := " ".intercalate ((List.range 3).map fun k => if k == place then i else if k == at_ then l else n)
  runText s!"theorem {thm} (s : List (BitVec 8)) (hs : (s.length : Int) ≤ 9223372036854775807) (b : Nat) (r : List (BitVec 8))
    (h : {ns}.implementation s b = .done r) : r = s.map {g} := by
  have pass : ∀ (i : Int) (l : List (BitVec 8)), -1 ≤ i → i < s.length → l.length = s.length → {ns}.step s {state "i" "l" "(s.length : Int)"} =
      if i + 1 < s.length then {Step}.next {state "(i + 1)" s!"(l.set (i + 1).toNat ({g} ((l[(i + 1).toNat]?).getD 0)))" "(s.length : Int)"} else {Step}.done l := by
    intro i l h1 h2 h3
    have w : (BitVec.ofInt 64 (1 + i)).toInt = i + 1 := by rw [RuleInside.wrap64 _ (by omega)]; omega
    unfold {ns}.step {g}
    simp only [w, h3]
    by_cases c : i + 1 < (s.length : Int)
    · have c' : 0 ≤ i + 1 ∧ i + 1 < (s.length : Int) := by omega
      simp only [if_pos c, if_pos c']
      (repeat' split) <;> first | rfl | exact congrArg (fun z => {Step}.next {state "(i + 1)" "z" "(s.length : Int)"}) (RuleTwins.set_same _ _ _ rfl)
    · simp only [if_neg c]
  have all : ∀ (k : Nat) (i : Int), -1 ≤ i → i < s.length →
      {ns}.run s k {state "i" s!"((s.take (i + 1).toNat).map {g} ++ s.drop (i + 1).toNat)" "(s.length : Int)"} = {Step}.done r → r = s.map {g} := by
    intro k
    induction k with
    | zero => intro i h1 h2 h; cases h
    | succ k ih =>
      intro i h1 h2 h
      simp only [{ns}.run] at h
      rw [pass i _ h1 h2 (RuleTwins.copy_length _ _ _)] at h
      by_cases c : i + 1 < (s.length : Int)
      · rw [if_pos c, RuleTwins.copy_next _ _ _ (by omega), show (i + 1).toNat + 1 = (i + 1 + 1).toNat by omega] at h
        exact ih (i + 1) (by omega) c h
      · rw [if_neg c] at h
        rw [RuleTwins.copy_end _ _ _ (by omega)] at h
        cases h; rfl
  have e : {ns}.run s b {state "(-1)" "s" "(s.length : Int)"} = .done r := h
  refine all b (-1) (by omega) (by omega) ?_
  rw [show ((-1 : Int) + 1).toNat = 0 from rfl, ← RuleTwins.copy_start]; exact e"
  return some (g, thm)

/-- The conditions about inputs and the calls that only depend on inputs, deep in the code that `e` runs. -/
structure Deep where
  tests : Array Expr := #[]
  /-- The call, and the function that reads its result. -/
  calls : Array (Expr × Expr) := #[]
  seen : Array Expr := #[]

partial def visit (globals : Array Expr) (budget : Expr) (deep : Bool) (e : Expr) : StateRefT Deep MetaM Unit := do
  let found ← IO.mkRef (#[] : Array (Expr × Expr))
  let tests ← IO.mkRef (#[] : Array Expr)
  e.forEach fun x => do
    if let (`Vergo.Run.bind, #[_, _, r, _, _, _]) := x.getAppFnArgs then
      if r.isApp && isCall r.appArg! then found.modify (·.push (r.appArg!, r.appFn!))
    if let (``Eq, #[_, a, b]) := x.getAppFnArgs then
      if globals.contains a && b.isAppOf ``List.cons && !b.hasFVar && !b.hasLooseBVars then tests.modify (·.push x)
  if deep then
    for t in ← tests.get do unless (← get).tests.contains t do modify fun s => { s with tests := s.tests.push t }
  for (c, read) in ← found.get do
    let args := c.getAppArgs.pop
    unless args.any globals.contains do continue
    if (← get).seen.contains c then continue
    modify fun s => { s with seen := s.seen.push c }
    -- Arguments under a binder do not matter here.
    let args := args.map fun a => if a.hasLooseBVars then mkConst `RuleTwins.unknown else a
    let before := (← get).calls.size
    let ns := c.getAppFn.constName!.getPrefix
    let loop := (← getEnv).contains (ns ++ `run)
    for n in if loop then #[ns ++ `entry, ns ++ `step] else #[ns ++ `implementation] do
      let body ← lambdaTelescope (← getConstInfoDefn n).value fun xs b => do
        let b := b.replaceFVars xs[:args.size].toArray args
        let some f := xs[args.size]? | return b
        if (← inferType f).isConstOf ``Nat then return b.replaceFVar f budget
        return b
      visit globals budget true body
    if deep && loop && args.all globals.contains && (← get).calls.size == before then
      modify fun s => { s with calls := s.calls.push (c, read) }

def twinRule : MetaM Unit := do
  for text in aboutCalls do runText text
  let contract := mkConst `Contract.Contract
  forallTelescope (← getConstInfoDefn `Contract.Contract).value fun xs body => do
  let (``Exists, #[_, .lam _ _ goal _]) := body.getAppFnArgs | throwError "not a rule"
  let mut lctx ← getLCtx
  let mut inputs := #[]
  let mut given := #[]
  for h : i in [0:xs.size] do
    let x := xs[i]
    lctx := lctx.setUserName x.fvarId! (.mkSimple s!"v{i}")
    if ← isProp (← inferType x) then given := given.push x else inputs := inputs.push x
  withLCtx lctx (← getLocalInstances) do
  withLocalDeclD `b (mkConst ``Nat) fun b => do
  let some (Step, call, yes) := (goal.instantiate1 b).eq? | throwError "not a rule"
  let old := call.getAppFn.constName!
  if (← getEnv).contains (old.getPrefix ++ `run) then throwError "a rule with a loop"
  let rule := (← getConstInfoDefn old).value.beta call.getAppArgs
  let run := mkConst `Vergo.Run.bind
  discard <| pure run
  -- The copies.
  let mut maps := #[]
  let mut copies : Array (Expr × Expr × Name × Expr) := #[]
  let found ← (visit inputs b false rule).run {} 
  for c in found.2.seen do
    let args := c.getAppArgs
    unless args.size == 2 && inputs.contains args[0]! do continue
    if let some (g, thm) ← copies? c.getAppFn.constName! maps.size then
      let some read := (← callReaders rule).find? (·.1 == c) | continue
      maps := maps.push g
      copies := copies.push (c, read.2, thm, ← mkAppM ``List.map #[mkConst g, args[0]!])
  let maps' := maps
  let copyTypes ← copies.mapM fun (c, read, _, v) => do mkEq (.app read c) (← doneOf (.app read c) v)
  withLocalDeclsDND (copyTypes.mapIdx fun i t => (Name.mkSimple s!"c{i}", t)) fun cs => do
  let (body, _) ← simplify maps' cs #[] rule
  let body := stripMaps maps' body
  let deep := (← (visit inputs b false body).run {}).2
  let tests := deep.tests
  withLocalDeclsDND (tests.mapIdx fun i t => (Name.mkSimple s!"t{i}", mkNot t)) fun ts => do
  let known ← ts.mapM fun t => mkAppM ``eq_false #[t]
  let ctx := xs ++ #[b] ++ cs ++ ts
  let env : Env := ⟨maps', inputs, ctx, known ++ cs, b⟩
  let go : TwinM Unit := do
    -- The calls that run only once.
    let mut once := #[]
    for (c, read) in deep.calls do
      let c' ← match ← twinOf env c with
        | some h => pure ((← inferType h).eq?.get!.2.2)
        | none => pure c
      unless once.any (·.1 == c') do once := once.push (c', read)
    if once.isEmpty && maps'.isEmpty then throwError "nothing to do twice"
    let types ← once.mapM fun (c, read) => return (← whnfR (← inferType (.app read c))).appArg!
    withLocalDeclsDND (types.mapIdx fun i t => (Name.mkSimple s!"r{i}", t)) fun rs => do
    let hypTypes ← (once.zip rs).mapM fun ((c, read), r) => do mkEq (.app read c) (← doneOf (.app read c) r)
    withLocalDeclsDND (hypTypes.mapIdx fun i t => (Name.mkSimple s!"e{i}", t)) fun es => do
    let env : Env := ⟨maps', inputs ++ rs, ctx ++ rs ++ es, known ++ cs ++ es, b⟩
    let (short, proof) ← normal env rule
    prove `TwinBody (← mkForallFVars env.ctx (← mkEq call short)) (← mkLambdaFVars env.ctx proof)
    let some steps := Step.constName? | throwError "no step"
    let bind (read c v e : Expr) : MetaM Expr := do
      mkAppM `Vergo.Run.bind #[.app read c, ← mkLambdaFVars #[v] e, mkConst (steps ++ `panic), mkConst (steps ++ `exhausted)]
    let mut whole := short
    for ((c, read), r) in (once.zip rs).reverse do whole ← bind read c r whole
    for (c, read, _, v) in copies.reverse do
      whole ← withLocalDeclD `copy (← inferType v) fun x => bind read c x whole
    define (`TwinRule ++ `implementation) (← mkLambdaFVars (inputs.push b) whole)
    let goal ← mkEq (mkAppN (mkConst (`TwinRule ++ `implementation)) (inputs.push b)) yes
    define `TwinGoal (← mkForallFVars (xs ++ ts) (← mkAppM ``Exists #[← mkLambdaFVars #[b] goal]))
    let mut text := s!"  intro all {← namesOf xs}\n"
    for (t, p) in ts.zip tests do
      let v ← nameOf (p.getArg! 1)
      text := text ++ s!"  by_cases {← nameOf t} : {v} = {← ppExpr (p.getArg! 2)}\n  · subst {← nameOf t}; exact ⟨12, by rfl⟩\n"
    text := text ++ s!"  obtain ⟨b, h⟩ := all {← namesOf (xs ++ ts)}\n  unfold TwinRule.implementation at h\n"
    for ((c, read, thm, _), h) in copies.zip cs do
      let v ← nameOf c.appFn!.appArg!
      text := text ++ s!"  obtain ⟨x, {← nameOf h}, h⟩ := RuleTwins.from_done h (by simp) (by simp)
  have q : {c.getAppFn.constName!} {v} b = .done x := by
    generalize {c.getAppFn.constName!} {v} b = w at *
    cases w <;> simp_all [{read.constName!}]
  have q := {thm} {v} (by omega) b x q
  subst q\n"
    for (r, e) in rs.zip es do
      text := text ++ s!"  obtain ⟨{← nameOf r}, {← nameOf e}, h⟩ := RuleTwins.from_done h (by simp) (by simp)\n"
    text := text ++ s!"  exact ⟨b, (TwinBody {← namesOf env.ctx}).trans h⟩"
    proveBy `twin_rule_proof (← mkArrow (mkConst `TwinGoal) contract) text
  discard <| go.run {}
where
  doneOf (call v : Expr) : MetaM Expr := do
    let α := (← whnfR (← inferType call)).appArg!
    return mkApp2 (mkConst `Vergo.Run.done) α v
  callReaders (e : Expr) : MetaM (Array (Expr × Expr)) := do
    let out ← IO.mkRef #[]
    e.forEach fun x => do if x.isApp && isCall x.appArg! then out.modify (·.push (x.appArg!, x.appFn!))
    out.get

/-- Write the shorter model of the rule. If there is none, this only says so to the next proof. -/
elab "twin_rule" : command => do
  let before ← get
  -- An error that Lean finds later would not get here, and would fail the whole proof.
  try liftTermElabM (withOptions (Elab.async.set · false) twinRule)
  catch ex =>
    set before
    if (← getOptions).getBool `vergo.show_twins then throw ex

end RuleTwins
