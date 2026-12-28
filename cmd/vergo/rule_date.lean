
/- The proof steps for rules that use dates. -/
namespace RuleTimes

open Lean Meta Elab Tactic RuleArithmetic

/-- The hour, the minute and the second of a time of day make that time of day. -/
theorem clock_parts (a c : Int) : a + c / 3600 * 3600 + c % 3600 / 60 * 60 + c % 60 = a + c := by omega

/-- What linear arithmetic proves without the hypotheses about whole times. Their
large factors make the others slow. -/
def linearDays? (p : Expr) : TacticM (Option Expr) := withMainContext do
  let m ← mkFreshExprSyntheticOpaqueMVar p
  let mut g := m.mvarId!
  for d in (← getLCtx).decls.toArray.reverse.reduceOption do
    if d.isImplementationDetail then continue
    if ((← instantiateMVars d.type).find? (·.isAppOfArity `Vergo.Time.total 1)).isSome then
      try g ← g.clear d.fvarId catch _ => pure ()
  let gs ← getGoals
  setGoals [g]
  let h ← linear? (← instantiateMVars p)
  setGoals gs
  let some h := h | return none
  g.assign h
  return some (← instantiateMVars m)

/-- What linear arithmetic proves. The parts of a conjunction are easier one by one. -/
partial def linearAll? (p : Expr) : TacticM (Option Expr) := do
  if let (``And, #[a, b]) := p.getAppFnArgs then
    let some x ← linearAll? a | return none
    let some y ← linearAll? b | return none
    return some (mkApp4 (mkConst ``And.intro) a b x y)
  if (p.find? (·.isAppOfArity `Vergo.Time.total 1)).isNone then
    if let some h ← linearDays? p then return some h
  linear? p

/-- Whether `h` is already known. -/
def knows (p : Expr) : TacticM Bool := return (← known? p).isSome

/-- Learn what `lemm` says under a condition that linear arithmetic can check. The
result is false if it can't, or if this is known. -/
def learnIf (lemm : Name) (args : Array Expr) : TacticM Bool := do
  let f ← withMainContext <| mkAppOptM lemm (args.map some)
  let .forallE _ p _ _ ← withMainContext do whnfR (← instantiateMVars (← inferType f)) | throwError "no condition"
  let some h ← linearAll? p | return false
  if ← knows (← withMainContext do instantiateMVars (← inferType (mkApp f h))) then return false
  learn (pure (mkApp f h))
  return true

/-- The two parts of a conjunction. -/
def parts (h : Expr) : TacticM (Expr × Expr) := withMainContext do
  let (``And, #[a, b]) := (← instantiateMVars (← inferType h)).getAppFnArgs | throwError "no conjunction"
  return (mkApp3 (mkConst ``And.left) a b h, mkApp3 (mkConst ``And.right) a b h)

/-- The three parts of a conjunction, as equations to calculate with. A rule may
use only some of them. -/
def calculateAll (h : Expr) : TacticM Unit := do
  let (year, rest) ← parts h
  let (month, day) ← parts rest
  let mut used := false
  for part in [year, month, day] do
    try calculate (pure part); used := true catch _ => pure ()
  unless used do throwError "no part of the date is used"

/-- Learn the range of all times for `t`. -/
def learnRange (t : Expr) : TacticM Unit := do
  let some valid ← known? (mkApp (mkConst `Vergo.Time.Valid) t) | return
  let fact ← withMainContext <| mkAppM `Proof.RuleTimes.total_range #[valid]
  unless ← knows (← withMainContext do instantiateMVars (← inferType fact)) do learn (pure fact)

/-- An equation `total t = v`, through the times that are the same as `t`. -/
partial def totalOf (t : Expr) (fuel : Nat := 8) : TacticM (Option (Expr × Expr)) := do
  let found ← withMainContext do (← getLCtx).findDeclM? fun d => do
    let some (_, x, v) := (← instantiateMVars d.type).eq? | return none
    return if x.isAppOfArity `Vergo.Time.total 1 && x.appArg! == t then some (d.toExpr, v) else none
  let some (h, v) := found | return none
  if fuel != 0 && v.isAppOfArity `Vergo.Time.total 1 then
    if let some (k, w) ← totalOf v.appArg! (fuel - 1) then
      return some (← withMainContext <| mkAppM ``Eq.trans #[h, k], w)
  return some (h, v)

/-- The day, the time of day and the nanoseconds in
`(day * 86400 + clock - K) * 1000000000 + ns`. -/
def dayIn (v : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let (``HAdd.hAdd, #[_, _, _, _, a, n]) := v.getAppFnArgs | return none
  let (``HMul.hMul, #[_, _, _, _, a, _]) := a.getAppFnArgs | return none
  let (``HSub.hSub, #[_, _, _, _, a, _]) := a.getAppFnArgs | return none
  let rec go (a : Expr) (fuel : Nat) : MetaM (Option (Expr × Expr)) := do
    match fuel, a.getAppFnArgs with
    | _, (``HMul.hMul, #[_, _, _, _, x, n]) => do
      if number? n == some 86400 then return some (x, toExpr (0 : Int)) else return none
    | fuel + 1, (``HAdd.hAdd, #[_, _, _, _, a, b]) => do
      let some (d, c) ← go a fuel | return none
      if number? c == some 0 then return some (d, b)
      return some (d, ← mkAppM ``HAdd.hAdd #[c, b])
    | _, _ => return none
  let some (d, c) ← go a 5 | return none
  return some (d, c, n)

/-- The clock of UTC. -/
def utcClock : Expr := toExpr (0 : Int)

/-- Give the day and the time of day of `t` names, on a clock with this offset. -/
def nameDay (t : Expr) (offset : Expr := utcClock) : TacticM Unit := do
  for f in [`Vergo.Time.dayNumber, `Vergo.Time.clockOf] do
    let e ← withMainContext <| Term.exprToSyntax (mkApp2 (mkConst f) t offset)
    evalTactic (← `(tactic| (obtain ⟨made, same⟩ : ∃ made, $e = made := ⟨_, rfl⟩; simp only [same] at *; clear same)))

/-- Learn that `d` is far from the first and the last day, if it is. -/
def learnNear (d : Expr) : TacticM Unit := do
  if (number? d).isSome then return
  let some h ← linearAll? (← withMainContext do
    mkAppM ``And #[← mkAppM ``LE.le #[toExpr (1000000 : Int), d], ← mkAppM ``LE.le #[d, toExpr (213503982000000 : Int)]]) | return
  unless ← knows (← withMainContext do instantiateMVars (← inferType h)) do learn (pure h)

/-- A date that code made says its day and its time of day. -/
def madeDay (t valid : Expr) : TacticM Bool := do
  let some (e, v) ← totalOf t | return false
  unless v.hasFVar do return false
  let some (d, c, n) ← withMainContext <| dayIn v | return false
  let f ← withMainContext <| mkAppOptM `Proof.RuleTimes.day_made #[t, valid, d, c, n]
  let .forallE _ e' _ _ ← withMainContext do instantiateMVars (← inferType f) | return false
  let some h ← (if e'.eq?.map (·.2.2) == some v then pure (some e) else do
    let some same ← linearAll? (← withMainContext <| mkEq v (e'.eq?.get!.2.2)) | return none
    return some (← withMainContext <| mkAppM ``Eq.trans #[e, same])) | return false
  let f := mkApp f h
  let .forallE _ p _ _ ← withMainContext do instantiateMVars (← inferType f) | return false
  let some h ← linearAll? p | return false
  let (day, clock) ← parts (mkApp f h)
  learnNear d
  let mut named := false
  for (same, x) in [(day, d), (clock, c)] do
    if x.isFVar || (number? x).isSome then
      try calculate (pure same) catch _ => pure ()
    else
      learn (pure same)
      named := true
  if named then nameDay t
  return true

/-- Use what `fact` says about the day and the time of day of `t`, which become
unknown numbers. -/
def makeDay (t fact : Expr) : TacticM Unit := do
  learn (pure fact)
  learnNear (mkApp2 (mkConst `Vergo.Time.dayNumber) t utcClock)
  -- The day of a constant is a constant.
  let total := mkApp (mkConst `Vergo.Time.total) t
  let value? ← withMainContext do (← getLCtx).findDeclM? fun d => do
    let some (_, x, v) := (← instantiateMVars d.type).eq? | return none
    return if x == total && !v.hasFVar && !v.hasMVar then some v else none
  if let some v := value? then
    let v ← withMainContext <| unsafe Meta.evalExpr Int (mkConst ``Int) v
    let seconds := v / 1000000000 + 9223371966606163200
    for (f, n) in [(`Vergo.Time.dayNumber, seconds / 86400), (`Vergo.Time.clockOf, seconds % 86400)] do
      if let some h ← linearAll? (← withMainContext <| mkEq (mkApp2 (mkConst f) t utcClock) (toExpr n)) then
        try calculate (pure h) catch _ => pure ()
    return
  nameDay t

/-- A proof that the location `l` is UTC: address 1, or 0 in a struct. -/
def isUTC? (l : Expr) : TacticM (Option Expr) := withMainContext do
  let zero ← mkAppOptM ``OfNat.ofNat #[← inferType l, some (mkRawNatLit 0), none]
  let one ← mkAppOptM ``OfNat.ofNat #[← inferType l, some (mkRawNatLit 1), none]
  let left ← mkEq l zero
  let right ← mkEq l one
  if l == zero then return some (mkApp3 (mkConst ``Or.inl) left right (← mkEqRefl l))
  if l == one then return some (mkApp3 (mkConst ``Or.inr) left right (← mkEqRefl l))
  if let some h ← known? left then return some (mkApp3 (mkConst ``Or.inl) left right h)
  if let some h ← known? right then return some (mkApp3 (mkConst ``Or.inr) left right h)
  return none

def firstOf (y m : Int) : Int :=
  let z := y - (if m < 3 then 1 else 0) + 292277022400
  146097 * (z / 100) / 4 + 1461 * (z % 100) / 4 + (979 * (if m < 3 then m + 12 else m) - 2919) / 32 - 1

/-- What code still has to calculate before a number can be used. -/
def pending (e : Expr) : Bool := e.hasLooseBVars || hasIf e || (e.find? fun x =>
  x.isAppOf `Vergo.Time.dayNumber || x.isAppOf `Vergo.Time.clockOf || x.isAppOf `Vergo.Time.wrap64 || x.isAppOfArity `Vergo.Time.total 1 && !x.appArg!.isFVar).isSome

/-- The date of day `d`: the one that is known for the same day, one that the rule
names, or some date. -/
def dateStep (d : Expr) (terms : Array Expr) : TacticM Bool := do
  if let some n := number? d then
    if 0 ≤ n && n < 213503982334602 then
      let facts ← withMainContext <| mkAppM `Proof.RuleTimes.date_eq #[d]
      let mut rest := facts
      let mut type ← withMainContext do instantiateMVars (← inferType facts)
      let mut done := false
      for i in [0:3] do
        let (part, eq) ← if i < 2 then do
            let part ← withMainContext <| mkAppM ``And.left #[rest]
            let eq := type.appFn!.appArg!
            rest ← withMainContext <| mkAppM ``And.right #[rest]
            type := type.appArg!
            pure (part, eq)
          else pure (rest, type)
        let some (_, _, value) := eq.eq? | throwError "no equation"
        let v ← withMainContext <| unsafe Meta.evalExpr Int (mkConst ``Int) value
        let p ← withMainContext <| mkDecideProof (← mkEq value (toExpr v))
        try calculate (mkAppM ``Eq.trans #[part, p]); done := true catch _ => pure ()
      return done
  let mine ← withMainContext <| mkAppM `Vergo.Time.yearOf #[d]
  let month ← withMainContext <| mkAppM `Vergo.Time.monthOf #[d]
  -- Known is what `first (yearOf d) (monthOf d)` is part of.
  if terms.any fun e => e.isAppOfArity `Vergo.Time.first 2 && e.appFn!.appArg! == mine && e.appArg! == month then return false
  for e in terms do
    if pending e then continue
    match e.getAppFnArgs with
    | (`Vergo.Time.first, #[y, m]) =>
      let known := y.isAppOfArity `Vergo.Time.yearOf 1 && m.isAppOfArity `Vergo.Time.monthOf 1 && y.appArg! == m.appArg!
      if known then
        let other := y.appArg!
        if let some h ← linearAll? (← withMainContext <| mkEq d other) then
          calculateAll (← withMainContext <| mkAppM `Proof.RuleTimes.same_date #[h])
          return true
      let f ← withMainContext <| mkAppOptM `Proof.RuleTimes.date_of #[y, m, d]
      let .forallE _ p _ _ ← withMainContext do whnfR (← instantiateMVars (← inferType f)) | throwError "no condition"
      if let some h ← linearAll? p then
        calculateAll (mkApp f h)
        return true
      let f ← withMainContext <| mkAppOptM `Proof.RuleTimes.date_before #[y, m, d]
      let .forallE _ p _ _ ← withMainContext do whnfR (← instantiateMVars (← inferType f)) | throwError "no condition"
      if let some h ← linearAll? p then
        let facts := mkApp f h
        let (year, rest) ← parts facts
        let (month, day) ← parts rest
        if ← knows (← withMainContext do instantiateMVars (← inferType day)) then return false
        learn (pure day)
        for part in [year, month] do
          try calculate (pure part) catch _ => pure ()
        return true
    | _ => continue
  learnIf `Proof.RuleTimes.date_facts #[d]

/-- Give the year and the month of `first y m` names, when it comes from a month
that may be out of range. -/
def nameMonth (y m year before : Expr) : TacticM Unit := withMainContext do
  let [y, m, year, before] ← [y, m, year, before].mapM (Term.exprToSyntax ·) | return
  evalTactic (← `(tactic| (
    obtain ⟨month, sameMonth⟩ : ∃ month, $m = month := ⟨_, rfl⟩
    obtain ⟨year, sameYear⟩ : ∃ year, $y = year := ⟨_, rfl⟩
    have facts : 12 * year + month = 12 * $year + $before + 1 ∧ 1 ≤ month ∧ month ≤ 12 := by omega
    simp only [sameMonth, sameYear] at *
    clear sameMonth sameYear)))

/-- Split on a condition about the inputs that has nothing to do with times. -/
elab "guard_step" : tactic => do
  let some e ← nextIf | throwError "no if"
  if (e.getArg! 1).getUsedConstants.any (`Vergo.Time).isPrefixOf then throwError "a condition about times"
  evalTactic (← `(tactic| (split_if <;> try simp only [Decidable.not_not, gt_iff_lt, ge_iff_le, BitVec.lt_def, BitVec.le_def, BitVec.reduceToNat] at *)))

/-- Deal with one call about the calendar whose arguments are known. -/
elab "date_step" : tactic => do
  let terms ← allTerms
  let mut seen : Array Expr := #[]
  for e in terms do
    if hasIf e then continue
    match e.getAppFnArgs with
    | (`Vergo.Time.offsetAt, #[l, m]) =>
      if let some h ← isUTC? l then return ← calculate (mkAppM `Proof.RuleTimes.offset_zero #[h, m])
      let (`Vergo.Time.moment, #[t]) := m.getAppFnArgs | continue
      let some valid ← known? (mkApp (mkConst `Vergo.Time.Valid) t) | continue
      return ← calculate (mkAppM `Proof.RuleTimes.offset_total #[valid, l])
    | (`Proof.RuleTimes.zoneAt, #[l, a]) =>
      if let some h ← isUTC? l then return ← calculate (mkAppM `Proof.RuleTimes.zone_zero #[h, a])
      if pending a then continue
      -- Times that are the same moment have the same offset.
      for f in terms do
        if f == e then break
        let (`Proof.RuleTimes.zoneAt, #[k, b]) := f.getAppFnArgs | continue
        if hasIf f || pending b then continue
        let some same ← (if l == k then some <$> withMainContext (mkEqRefl l) else do known? (← withMainContext <| mkEq l k)) | continue
        let some h ← linearAll? (← withMainContext <| mkEq a b) | continue
        return ← calculate (mkAppM `Proof.RuleTimes.same_zone #[same, h])
    | (`Vergo.Time.dayNumber, #[t, offset]) | (`Vergo.Time.clockOf, #[t, offset]) =>
      if let (`Proof.RuleTimes.zoneAt, #[l, s]) := offset.getAppFnArgs then
        let some valid ← known? (mkApp (mkConst `Vergo.Time.Valid) t) | continue
        if pending s then continue
        learn (mkAppM `Proof.RuleTimes.zone_day #[valid, l, s])
        return ← nameDay t offset
      unless number? offset == some 0 do continue
      let some valid ← known? (mkApp (mkConst `Vergo.Time.Valid) t) | continue
      if ← madeDay t valid then return
      let f ← withMainContext <| mkAppM `Proof.RuleTimes.day_near #[valid]
      let .forallE _ p _ _ ← withMainContext do whnfR (← instantiateMVars (← inferType f)) | continue
      let mut near ← linearAll? p
      if near.isNone then
        learnRange t
        near ← linearAll? p
      let some h := near | continue
      return ← makeDay t (mkApp f h)
    | (`Vergo.Time.wrap64, #[x]) =>
      if pending x then continue
      let f ← withMainContext <| mkAppOptM `Proof.RuleTimes.wrap64_small #[x]
      let .forallE _ p _ _ ← withMainContext do whnfR (← instantiateMVars (← inferType f)) | continue
      let some h ← linearAll? p | continue
      return ← calculate (pure (mkApp f h))
    | (``BitVec.toInt, #[_, b]) =>
      if pending b then continue
      let f ← match b.getAppFnArgs with
        | (``BitVec.ofInt, #[_, x]) => withMainContext <| mkAppOptM `Proof.RuleTimes.wrap64_small #[x]
        | (``BitVec.ofNat, #[_, n]) => withMainContext <| mkAppOptM `Proof.RuleTimes.word_small #[n]
        | _ => continue
      let .forallE _ p _ _ ← withMainContext do whnfR (← instantiateMVars (← inferType f)) | continue
      let some h ← linearAll? p | continue
      let some (_, _, value) := (← withMainContext do instantiateMVars (← inferType (mkApp f h))).eq? | continue
      let type ← withMainContext <| mkEq e value
      unless ← withMainContext <| isDefEq (← withMainContext <| inferType (mkApp f h)) type do continue
      return ← calculate (mkExpectedTypeHint (mkApp f h) type)
    | (`Vergo.Time.yearOf, #[d]) | (`Vergo.Time.monthOf, #[d]) | (`Vergo.Time.dayOf, #[d]) =>
      if pending d || seen.contains d then continue
      seen := seen.push d
      if ← dateStep d terms then return
    | (`Vergo.Time.first, #[y, m]) =>
      if pending e then continue
      if let (some a, some b) := (number? y, number? m) then
        if -100000000000 ≤ a && a ≤ 100000000000 && 1 ≤ b && b ≤ 12 then
          let h ← withMainContext <| mkAppM `Proof.RuleTimes.first_eq #[y, m]
          let some (_, _, value) := (← withMainContext do instantiateMVars (← inferType h)).eq? | continue
          let p ← withMainContext <| mkDecideProof (← mkEq value (toExpr (firstOf a b)))
          return ← calculate (mkAppM ``Eq.trans #[h, p])
      if let (``HAdd.hAdd, #[_, _, _, _, year, q]) := y.getAppFnArgs then
        if let (``HDiv.hDiv, #[_, _, _, _, before, _]) := q.getAppFnArgs then
          if m.find? (·.isAppOf ``HMod.hMod) |>.isSome then return ← nameMonth y m year before
      let known := y.isAppOfArity `Vergo.Time.yearOf 1 && m.isAppOfArity `Vergo.Time.monthOf 1 && y.appArg! == m.appArg!
      if known then continue
      let mut before := true
      for f in terms do
        let (`Vergo.Time.first, #[z, n]) := f.getAppFnArgs | continue
        if f == e then before := false
        let known := z.isAppOfArity `Vergo.Time.yearOf 1 && n.isAppOfArity `Vergo.Time.monthOf 1 && z.appArg! == n.appArg!
        if f == e || pending f || !before && !known then continue
        if let some h ← linearAll? (← withMainContext do mkAppM ``And #[← mkEq y z, ← mkEq m n]) then
          return ← calculate (mkAppM `Proof.RuleTimes.same_first #[h])
      if y.isAppOfArity `Vergo.Time.yearOf 1 && number? m == some 1 then
        if ← learnIf `Proof.RuleTimes.year_day_facts #[y.appArg!] then return
      if ← learnIf `Proof.RuleTimes.first_bounds #[y, m] then return
    | (``Int.tmod, #[x, n]) =>
      if pending e then continue
      if ← learnIf `Proof.RuleTimes.tmod_range #[x, n] then return
    | (`Vergo.Time.utcDate, args) =>
      if args.size != 7 || pending e then continue
      for lemm in [`Proof.RuleTimes.utcDate_month, `Proof.RuleTimes.utcDate_plain] do
        let f ← withMainContext <| mkAppOptM lemm (args.map some)
        let .forallE _ p _ _ ← withMainContext do whnfR (← instantiateMVars (← inferType f)) | continue
        if let some h ← linearAll? p then
          makeTime e (pure (mkApp f h))
          evalTactic (← `(tactic| try simp only [clock_parts] at *))
          let y := args[0]!
          if y.isAppOfArity `Vergo.Time.yearOf 1 && args[1]! == mkApp (mkConst `Vergo.Time.monthOf) y.appArg! then
            let f ← withMainContext <| mkAppOptM `Proof.RuleTimes.first_day #[y.appArg!]
            let .forallE _ p _ _ ← withMainContext do whnfR (← instantiateMVars (← inferType f)) | return
            let some h ← linearAll? p | return
            let h ← withMainContext <| Term.exprToSyntax (mkApp f h)
            let last ← withMainContext do (← getLCtx).findDeclRevM? fun d => do
              return if ((← instantiateMVars d.type).find? (·.isAppOfArity `Vergo.Time.total 1)).isSome then some d.toExpr else none
            if let some last := last then
              let last ← withMainContext <| Term.exprToSyntax last
              evalTactic (← `(tactic| try simp only [($h).1, ($h).2] at $last:term))
          return
    | _ => continue
  throwError "no dates"

/-- The day of any time that the next condition is about. -/
elab "far_day" : tactic => do
  let some e ← nextIf | throwError "no if"
  let found := (e.getArg! 1).find? fun x =>
    (x.isAppOfArity `Vergo.Time.dayNumber 2 || x.isAppOfArity `Vergo.Time.clockOf 2) && number? x.appArg! == some 0 && !x.hasLooseBVars
  let some x := found | throwError "no day"
  let t := x.appFn!.appArg!
  let some valid ← known? (mkApp (mkConst `Vergo.Time.Valid) t) | throwError "not a known time"
  makeDay t (← withMainContext <| mkAppM `Proof.RuleTimes.day_facts #[valid])

/-- Split on the next condition, and say it without `decide`. -/
macro "date_split" : tactic => `(tactic|
  (split_if <;> try simp only [decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_false, decide_eq_false_iff_not] at *))

/-- The same for a time or a date that may be out of range. -/
elab "far_date" : tactic => do
  let terms ← allTerms
  for e in terms do
    if let (``BitVec.toInt, #[_, b]) := e.getAppFnArgs then
      if let (``BitVec.ofInt, #[_, x]) := b.getAppFnArgs then
        unless pending x do return ← calculate (mkAppM `Proof.RuleTimes.word_wrap #[x])
  for e in terms do
    if hasIf e then continue
    if e.isAppOfArity `Vergo.Time.dayNumber 2 || e.isAppOfArity `Vergo.Time.clockOf 2 then
      unless number? e.appArg! == some 0 do continue
      let t := e.appFn!.appArg!
      let some valid ← known? (mkApp (mkConst `Vergo.Time.Valid) t) | continue
      return ← makeDay t (← withMainContext <| mkAppM `Proof.RuleTimes.day_facts #[valid])
    let args := e.getAppArgs
    let some lemm := (if e.isAppOfArity `Vergo.Time.utcDate 7 then some `Proof.RuleTimes.utcDate_facts
      else if e.isAppOfArity `Vergo.Time.zoneDate 8 then some `Proof.RuleTimes.zoneDate_facts else none) | continue
    let mut fits := args.extract 7 args.size
    for x in args[:7] do
      fits := fits.push (← if x.isAppOf `Vergo.Time.wrap64 then withMainContext <| mkAppM `Proof.RuleTimes.wrap64_range #[x.appArg!] else inRange x)
    return ← makeTime e (mkAppM lemm fits)
  throwError "no dates"

/-- Two days that turn out to be the same day, once the conditions are known. -/
elab "same_days" : tactic => do
  let mut days : Array Expr := #[]
  for e in ← allTerms do
    if (e.isAppOfArity `Vergo.Time.yearOf 1 || e.isAppOfArity `Vergo.Time.monthOf 1 || e.isAppOfArity `Vergo.Time.dayOf 1)
        && e.appArg!.isFVar && !days.contains e.appArg! then days := days.push e.appArg!
  for i in [0:days.size] do
    for j in [0:i] do
      if let some h ← linearAll? (← withMainContext <| mkEq days[i]! days[j]!) then return ← replaceBy (pure h)
  throwError "no equal days"

end RuleTimes
