import RuleArithmetic

/- What loops do with maps and with the lists that they build.

   A map is a list of its entries, in which the first one with a key counts. What
   a loop knows about such a map is true for every key, and what it knows about a
   list is true for every index. The tactic `map_rule` proves such facts from
   others: it uses every known fact for the keys and the indexes that are
   mentioned, and then only facts about these are left. -/
namespace RuleLoop
open Lean Meta Elab Tactic RuleArithmetic

/-! ### Facts for all keys or indexes -/

/-- `Q` is true for the indexes from `lo` up to `hi`. -/
def Each (lo hi : Int) (Q : Nat → Prop) : Prop := ∀ j : Nat, lo ≤ (j : Int) → (j : Int) < hi → Q j

theorem Each.start {lo hi : Int} (Q : Nat → Prop) (h : hi ≤ lo) : Each lo hi Q := fun _ _ _ => by omega

theorem Each.up {lo i i' : Int} {Q : Nat → Prop} (h : Each lo i Q) (q : Q i.toNat) (e : i' ≤ i + 1) : Each lo i' Q := by
  intro j a b
  by_cases c : (j : Int) < i
  · exact h j a c
  · rwa [show i.toNat = j by omega] at q

theorem Each.down {hi i i' : Int} {Q : Nat → Prop} (h : Each (i + 1) hi Q) (q : Q i.toNat) (e : i ≤ i' + 1) : Each (i' + 1) hi Q := by
  intro j a b
  by_cases c : i + 1 ≤ (j : Int)
  · exact h j c b
  · rwa [show i.toNat = j by omega] at q

theorem Each.part {lo hi lo' hi' : Int} {Q : Nat → Prop} (h : Each lo hi Q) (a : lo ≤ lo') (b : hi' ≤ hi) : Each lo' hi' Q :=
  fun j c d => h j (by omega) (by omega)

/-- `Q` is true for some index from `lo` up to `hi`. -/
def Among (lo hi : Int) (Q : Nat → Prop) : Prop := ∃ j : Nat, lo ≤ (j : Int) ∧ (j : Int) < hi ∧ Q j

/-- `P` is true for every key. -/
def Keys {α : Type} (P : α → Prop) : Prop := ∀ k, P k

/-- `Q` is true for every two indexes up to `hi`, the smaller one first. -/
def Pairs (hi : Int) (Q : Nat → Nat → Prop) : Prop := ∀ i j : Nat, i < j → (j : Int) < hi → Q i j

theorem not_each {lo hi : Int} {Q : Nat → Prop} : (¬ Each lo hi Q) = Among lo hi fun j => ¬ Q j := by
  simp only [Each, Among, Classical.not_forall, exists_prop]
theorem not_among {lo hi : Int} {Q : Nat → Prop} : (¬ Among lo hi Q) = Each lo hi fun j => ¬ Q j := by
  simp only [Each, Among, not_exists, not_and]
theorem not_keys {α : Type} {P : α → Prop} : (¬ Keys P) = ∃ k, ¬ P k := by simp only [Keys, Classical.not_forall]
theorem not_pairs {hi : Int} {Q : Nat → Nat → Prop} : (¬ Pairs hi Q) = ∃ i j : Nat, i < j ∧ (j : Int) < hi ∧ ¬ Q i j := by
  simp only [Pairs, Classical.not_forall, exists_prop]
theorem some_each {G : Prop} {lo hi : Int} {Q : Nat → Prop} (h : G → Among lo hi Q) : ∃ j : Nat, G → lo ≤ (j : Int) ∧ (j : Int) < hi ∧ Q j := by
  by_cases g : G
  · exact (h g).imp fun _ h _ => h
  · exact ⟨0, fun g' => absurd g' g⟩
theorem some_either {G a b : Prop} (h : G → a ∨ b) : ∃ c : Prop, (c → a) ∧ (G ∧ ¬ c → b) :=
  ⟨a, id, fun h' => (h h'.1).resolve_left h'.2⟩
theorem of_not_not' {a : Prop} (h : ¬ ¬ a) : a := Classical.not_not.1 h
theorem either_of_implies {a b : Prop} (h : a → b) : ¬ a ∨ b := by by_cases c : a <;> simp [c, h]
theorem either_of_not_and {a b : Prop} (h : ¬ (a ∧ b)) : ¬ a ∨ ¬ b := by by_cases c : a <;> simp_all
theorem or_imp' {a b : Prop} : (a ∨ b) = (¬ a → b) := by by_cases h : a <;> simp [h]

/-! ### What a map has after a write -/

theorem look_cons {α β : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (a : α) (b : β) (m : List (α × β)) (k : α) :
    ((a, b) :: m).lookup k = if k = a then some b else m.lookup k := by
  simp only [List.lookup]; split <;> rename_i h <;> simp_all

theorem look_filter {α β : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (a : α) (m : List (α × β)) (k : α) :
    (m.filter fun e => !(e.1 == a)).lookup k = if k = a then none else m.lookup k := by
  induction m with
  | nil => simp
  | cons e m ih =>
    obtain ⟨x, y⟩ := e
    by_cases h : x = a
    · subst h; simp only [List.filter, beq_self_eq_true, Bool.not_true, ih, look_cons]; split <;> simp_all
    · have : (x == a) = false := by simp [h]
      simp only [List.filter, this, Bool.not_false, look_cons, ih]; split <;> simp_all

theorem has_cons {α β : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (a : α) (b : β) (m : List (α × β)) (k : α) :
    ((((a, b) :: m).lookup k).isSome = true) = (k = a ∨ (m.lookup k).isSome = true) := by
  rw [look_cons]; split <;> simp_all
theorem has_filter {α β : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (a : α) (m : List (α × β)) (k : α) :
    (((m.filter fun e => !(e.1 == a)).lookup k).isSome = true) = (¬ k = a ∧ (m.lookup k).isSome = true) := by
  rw [look_filter]; split <;> simp_all
theorem has_nil {α β : Type} [BEq α] (k : α) : ((([] : List (α × β)).lookup k).isSome = true) = False := by simp
theorem get_cons {α β : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (a : α) (b : β) (m : List (α × β)) (k : α) (z : β) :
    (((a, b) :: m).lookup k).getD z = if k = a then b else (m.lookup k).getD z := by
  rw [look_cons]; split <;> rfl
theorem get_filter {α β : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (a : α) (m : List (α × β)) (k : α) (z : β) :
    ((m.filter fun e => !(e.1 == a)).lookup k).getD z = if k = a then z else (m.lookup k).getD z := by
  rw [look_filter]; split <;> rfl
theorem get_nil {α β : Type} [BEq α] (k : α) (z : β) : (([] : List (α × β)).lookup k).getD z = z := rfl
theorem get_absent {α β : Type} [BEq α] (m : List (α × β)) (k : α) (z : β) :
    (m.lookup k).isSome = true ∨ (m.lookup k).getD z = z := by cases m.lookup k <;> simp

theorem absent_not_has {α : Type} (x : Option α) : x.isNone = !x.isSome := by cases x <;> rfl

theorem mem_dedup {α : Type} [BEq α] [LawfulBEq α] {a : α} : ∀ {l : List α}, a ∈ l.eraseDups ↔ a ∈ l
  | [] => by simp
  | b :: l => by
    have : (l.filter fun c => !c == b).length < (b :: l).length :=
      Nat.lt_succ_of_le (List.length_filter_le _ _)
    rw [List.eraseDups_cons, List.mem_cons, List.mem_cons, mem_dedup, List.mem_filter]
    by_cases h : a = b <;> simp [h]
termination_by l => l.length

theorem lookup_isSome {α β : Type} [BEq α] [LawfulBEq α] {k : α} :
    ∀ {m : List (α × β)}, (m.lookup k).isSome = true ↔ k ∈ m.map Prod.fst
  | [] => by simp
  | (a, b) :: m => by
    rw [List.lookup, List.map_cons, List.mem_cons]
    split
    · rename_i h; simp [eq_of_beq h]
    · rename_i h
      have : k ≠ a := by intro e; simp [e] at h
      simp [this, lookup_isSome]

theorem dedup_filter {α : Type} [BEq α] [LawfulBEq α] (p : α → Bool) : ∀ l : List α, (l.filter p).eraseDups = l.eraseDups.filter p
  | [] => by simp
  | b :: l => by
    have : (l.filter fun c => !c == b).length < (b :: l).length := Nat.lt_succ_of_le (List.length_filter_le _ _)
    have : l.length < (b :: l).length := Nat.lt_succ_self _
    by_cases h : p b
    · rw [List.filter_cons_of_pos h, List.eraseDups_cons, List.eraseDups_cons, List.filter_cons_of_pos h, List.filter_filter,
        ← dedup_filter p (l.filter fun c => !c == b), List.filter_filter]
      congr 3; funext c; exact Bool.and_comm _ _
    · rw [List.filter_cons_of_neg h, List.eraseDups_cons, List.filter_cons_of_neg h, dedup_filter p l, dedup_filter _ l, List.filter_filter]
      congr 1; funext c
      by_cases e : c = b
      · subst e; simp [h]
      · simp [e]
termination_by l => l.length

theorem length_without {α : Type} [BEq α] [LawfulBEq α] (a : α) : ∀ l : List α, l.eraseDups.length =
    (l.eraseDups.filter fun c => !c == a).length + if a ∈ l then 1 else 0
  | [] => by simp
  | b :: l => by
    have : (l.filter fun c => !c == b).length < (b :: l).length := Nat.lt_succ_of_le (List.length_filter_le _ _)
    have ih := length_without a (l.filter fun c => !c == b)
    rw [List.eraseDups_cons, List.length_cons, ih]
    by_cases h : b = a
    · subst h
      simp
    · have h' : ¬ a = b := fun e => h e.symm
      rw [List.filter_cons_of_pos (by simp [h]), List.length_cons]
      simp only [List.mem_cons, h', false_or, List.mem_filter, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, not_false_eq_true, and_true]
      omega
termination_by l => l.length

/-- How many keys a map has. -/
theorem size_cons {α β : Type} [BEq α] [LawfulBEq α] (a : α) (b : β) (m : List (α × β)) :
    (((((a, b) :: m).map Prod.fst).eraseDups.length : Nat) : Int) =
      if (m.lookup a).isSome = true then ((m.map Prod.fst).eraseDups.length : Int) else ((m.map Prod.fst).eraseDups.length : Int) + 1 := by
  have := length_without a (m.map Prod.fst)
  simp only [List.map_cons, List.eraseDups_cons, List.length_cons, dedup_filter, lookup_isSome]
  split <;> simp_all
theorem size_filter {α β : Type} [BEq α] [LawfulBEq α] (a : α) (m : List (α × β)) :
    ((((m.filter fun e => !(e.1 == a)).map Prod.fst).eraseDups.length : Nat) : Int) =
      if (m.lookup a).isSome = true then ((m.map Prod.fst).eraseDups.length : Int) - 1 else ((m.map Prod.fst).eraseDups.length : Int) := by
  have := length_without a (m.map Prod.fst)
  have e : (m.filter fun e => !(e.1 == a)).map Prod.fst = (m.map Prod.fst).filter fun c => !c == a := by
    rw [List.filter_map]; rfl
  simp only [e, dedup_filter, lookup_isSome]
  split <;> simp_all <;> omega
theorem size_nil {α β : Type} [BEq α] : ((([] : List (α × β)).map Prod.fst).eraseDups.length : Nat) = 0 := by simp

theorem key_present {α β : Type} [BEq α] [LawfulBEq α] (m : List (α × β)) (d : α) (i : Nat) :
    ¬ i < (m.map Prod.fst).eraseDups.length ∨
      (m.lookup (((m.map Prod.fst).eraseDups[i]?).getD d)).isSome = true := by
  by_cases h : i < (m.map Prod.fst).eraseDups.length
  · refine .inr (lookup_isSome.2 (mem_dedup.1 ?_))
    rw [List.getElem?_eq_getElem h]
    exact List.getElem_mem h
  · exact .inl h

theorem at_append {α : Type} (l r : List α) (j : Nat) (d : α) :
    ((l ++ r)[j]?).getD d = if j < l.length then (l[j]?).getD d else (r[j - l.length]?).getD d := by
  rw [List.getElem?_append]; split <;> rfl
theorem at_push {α : Type} (l : List α) (x : α) (j : Nat) (d : α) :
    ((l ++ [x])[j]?).getD d = if j < l.length then (l[j]?).getD d else if j = l.length then x else d := by
  rw [List.getElem?_append]
  split
  · rfl
  · split
    · rename_i h; simp [h]
    · rw [List.getElem?_eq_none (by simp; omega)]; rfl
theorem at_one {α : Type} (x : α) (j : Nat) (d : α) : (([x])[j]?).getD d = if j = 0 then x else d := by
  cases j <;> simp
theorem at_nil {α : Type} (j : Nat) (d : α) : (([] : List α)[j]?).getD d = d := by simp

theorem not_true_of_false {b : Bool} (h : b = false) : ¬ b = true := by simp [h]
theorem not_false_of_true {b : Bool} (h : b = true) : ¬ b = false := by simp [h]

theorem place_cast (v : Int) : (0 ≤ v ∧ ((v.toNat : Nat) : Int) = v) ∨ (v < 0 ∧ v.toNat = 0) := by omega

theorem places (i j : Nat) : i = j ∨ i < j ∨ j < i := by omega

/-! ### Counting -/

open Classical in
/-- How many of the first `n` indexes satisfy `ok` and have the key `k`. -/
noncomputable def tallyUpTo {α : Type} (key : Nat → α) (ok : Nat → Prop) (k : α) : Nat → Int
  | 0 => 0
  | n + 1 => tallyUpTo key ok k n + if ok n ∧ key n = k then 1 else 0

/-- How many of the indexes up to `hi` satisfy `ok` and have the key `k`. -/
noncomputable def tally {α : Type} (hi : Int) (key : Nat → α) (ok : Nat → Prop) (k : α) : Int := tallyUpTo key ok k hi.toNat

theorem tally_range {α : Type} (hi : Int) (key : Nat → α) (ok : Nat → Prop) (k : α) :
    0 ≤ tally hi key ok k ∧ (tally hi key ok k ≤ hi ∨ hi < 0) ∧ (0 < hi ∨ tally hi key ok k = 0) := by
  have h : ∀ n : Nat, 0 ≤ tallyUpTo key ok k n ∧ tallyUpTo key ok k n ≤ n := by
    intro n
    induction n with
    | zero => simp [tallyUpTo]
    | succ n ih => simp only [tallyUpTo]; split <;> omega
  have := h hi.toNat
  unfold tally
  refine ⟨this.1, by omega, ?_⟩
  by_cases c : 0 < hi
  · exact .inl c
  · right; omega

theorem tally_up {α : Type} {hi hi' : Int} (key : Nat → α) (ok : Nat → Prop) (k : α) (h : 0 ≤ hi ∧ hi' = hi + 1) :
    ((ok hi.toNat ∧ key hi.toNat = k) ∧ tally hi' key ok k = tally hi key ok k + 1) ∨
      (¬ (ok hi.toNat ∧ key hi.toNat = k) ∧ tally hi' key ok k = tally hi key ok k) := by
  have e : hi'.toNat = hi.toNat + 1 := by omega
  simp only [tally, e, tallyUpTo]
  by_cases c : ok hi.toNat ∧ key hi.toNat = k <;> simp [c]

theorem tally_same {α : Type} {hi hi' : Int} (key : Nat → α) (ok : Nat → Prop) (k : α) (h : hi = hi') :
    tally hi key ok k = tally hi' key ok k := by rw [h]
/-! ### Search -/

/-- The map and the position if `e` is a key that a loop visits. -/
def visitedKey? (e : Expr) : Option (Expr × Expr × Expr) := do
  let (``Option.getD, #[_, get, d]) := e.getAppFnArgs | none
  let (``GetElem?.getElem?, #[_, _, _, _, _, keys, i]) := get.getAppFnArgs | none
  let (``List.eraseDups, #[_, _, fsts]) := keys.getAppFnArgs | none
  let (``List.map, #[_, _, _, m]) := fsts.getAppFnArgs | none
  return (m, d, i)


/-- Whether this is a fact for all keys or indexes. -/
def quantified (e : Expr) : Bool := (e.find? fun
  | .const n _ => (n matches ``Each | ``Among | ``Keys | ``Pairs | ``Exists)
  | _ => false).isSome

/-- A fact for all keys or indexes: `proof` proves `guard → fact`. -/
structure Known where
  guard : Expr
  fact : Expr
  proof : Expr
  age : Nat
  /-- Whether this says that the goal is false. -/
  opposite : Bool

/-- Whether the use of a fact gives another index or key. -/
partial def exists_ (e : Expr) (yes := true) : Bool :=
  let body (e : Expr) : Expr := match e with | .lam _ _ b _ => b | e => e
  match e.getAppFnArgs with
  | (``Not, #[a]) => exists_ a !yes
  | (``And, #[a, b]) | (``Or, #[a, b]) => exists_ a yes || exists_ b yes
  | (``Among, #[_, _, Q]) => yes || exists_ (body Q) yes
  | (``Each, #[_, _, Q]) => !yes || exists_ (body Q) yes
  | (``Keys, #[_, P]) => !yes || exists_ (body P) yes
  | (``Pairs, _) => !yes
  | _ => match e with
    | .forallE _ a b _ => exists_ a !yes || exists_ b yes
    | _ => false

/-- The subterms of `e`, also those with variables that `e` binds. -/
def insideOf (e : Expr) : Array Expr := Id.run do
  let mut out := #[]
  let mut todo := #[e]
  while !todo.isEmpty do
    let e := todo.back!
    todo := todo.pop
    match e with
    | .app f a => out := out.push e; todo := (todo.push f).push a
    | .lam _ t b _ | .forallE _ t b _ => todo := (todo.push t).push b
    | .mdata _ e => todo := todo.push e
    | _ => pure ()
  return out

/-- The lists that `e` reads at the bound variable `n`. -/
def listsAt (e : Expr) (n : Nat) : Array Expr := Id.run do
  let mut out := #[]
  let mut todo := #[(e, n)]
  while !todo.isEmpty do
    let (e, n) := todo.back!
    todo := todo.pop
    if e.isAppOfArity ``GetElem?.getElem? 7 && e.appArg! == .bvar n then
      let l := e.getArg! 5
      if !l.hasLooseBVars && !out.contains l then out := out.push l
    match e with
    | .app f a => todo := (todo.push (f, n)).push (a, n)
    | .lam _ t b _ | .forallE _ t b _ => todo := (todo.push (t, n)).push (b, n + 1)
    | .mdata _ e => todo := todo.push (e, n)
    | _ => pure ()
  return out

/-- The maps that `e` looks the bound variable `n` up in. -/
def mapsAt (e : Expr) (n : Nat) : Array Expr := Id.run do
  let mut out := #[]
  let mut todo := #[(e, n)]
  while !todo.isEmpty do
    let (e, n) := todo.back!
    todo := todo.pop
    if e.isAppOfArity ``List.lookup 5 && e.getArg! 3 == .bvar n then
      let m := e.getArg! 4
      if !m.hasLooseBVars && !out.contains m then out := out.push m
    match e with
    | .app f a => todo := (todo.push (f, n)).push (a, n)
    | .lam _ t b _ | .forallE _ t b _ => todo := (todo.push (t, n)).push (b, n + 1)
    | .mdata _ e => todo := todo.push (e, n)
    | _ => pure ()
  return out

/-- The lists that a pass appended something to. An element is at the end of each. -/
def appended : TacticM (Array Expr) := do
  let mut out := #[]
  let types ← withMainContext do
    (← getLCtx).foldlM (init := #[← instantiateMVars (← getMainTarget)]) fun ts d => return ts.push (← instantiateMVars d.type)
  for t in types do
    for e in insideOf t do
      if e.isAppOfArity ``HAppend.hAppend 6 then
        let l := e.getArg! 4
        unless l.hasLooseBVars || out.contains l do out := out.push l
  return out

macro "plain_maps" : tactic => `(tactic| ((try simp only [at_push] at *) <;> try simp only [has_cons, has_filter, has_nil, get_cons, get_filter, get_nil, size_cons, size_filter, size_nil,
  at_append, at_one, at_nil, Int.toNat_natCast, Int.reduceToNat, Int.toNat_zero, List.replicate_zero, List.length_append, List.length_cons, List.length_nil, Int.natCast_add,
  ne_eq, Classical.not_not, Classical.not_imp, not_or, Classical.not_and_iff_not_or_not, not_each, not_among, not_keys, not_pairs,
  gt_iff_lt, ge_iff_le, Bool.not_eq_true', Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_false, Bool.not_eq_true,
  absent_not_has, Bool.true_eq_false, Bool.false_eq_true, eq_self, if_true, if_false, not_true_eq_false, not_false_eq_true,
  true_and, and_true, false_and, and_false, true_or, or_true, false_or, or_false, true_implies, false_implies, implies_true, forall_const,
  Prod.mk.injEq] at *))

/-- Forget what `clearable` says, as far as nothing else depends on it. -/
def clearFacts (which : LocalDecl → MetaM Bool) : TacticM Unit := do
  let mut g ← getMainGoal
  for d in (← g.getDecl).lctx.decls.toArray.reverse.reduceOption do
    if !d.isImplementationDetail && (← g.withContext (which d)) then g ← g.tryClear d.fvarId
  replaceMainGoal [g]

/-- A proof of `p` from the hypotheses that say it as it is written, or that are
about numbers and have no conditions. -/
def simply? (p : Expr) : TacticM (Option Expr) := withMainContext do
  let mut facts := #[]
  let opposite := match p.not? with | some q => q | none => mkNot p
  -- `x = true` and `x = false`.
  let flipped := match p.eq? with
    | some (_, x, b) => if b.isConstOf ``Bool.true then some (x, ``Bool.false) else if b.isConstOf ``Bool.false then some (x, ``Bool.true) else none
    | none => none
  -- `p` can also be `¬ x = true` or `¬ x = false`.
  let same := match p.not?.bind (·.eq?) with
    | some (_, x, b) => if b.isConstOf ``Bool.true then some (x, ``Bool.false) else if b.isConstOf ``Bool.false then some (x, ``Bool.true) else none
    | none => none
  let mut numbers := false
  let number (e : Expr) : Bool := match e.getAppFnArgs with
    | (``LE.le, #[t, _, _, _]) | (``LT.lt, #[t, _, _, _]) | (``Eq, #[t, _, _]) => t.isConstOf ``Int || t.isConstOf ``Nat
    | _ => false
  numbers := number p || p.not?.any number
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let type ← instantiateMVars d.type
    if type == p then return some d.toExpr
    if type == opposite then return none
    if let some (_, x, b) := type.eq? then
      if let some (y, c) := flipped then if x == y && b.isConstOf c then return none
      if let some (y, c) := same then if x == y && b.isConstOf c then
        return some (← mkAppM (if c == ``Bool.false then ``not_true_of_false else ``not_false_of_true) #[d.toExpr])
    if numbers && (number type || type.not?.any number || (type.isAppOfArity ``And 2 && number (type.getArg! 0))) then facts := facts.push d.toExpr
  unless numbers do return none
  let saved ← saveState
  tryCatchRuntimeEx (do
      let m ← mkFreshExprSyntheticOpaqueMVar p
      let some g ← m.mvarId!.falseOrByContra | return some (← instantiateMVars m)
      g.withContext do
        let own := (← getLCtx).lastDecl.get!.toExpr
        Omega.omega (if facts.contains own then facts else facts.push own).toList g
      return some (← instantiateMVars m))
    (fun _ => do saved.restore; return none)

def dedupeTerms (es : Array Expr) : Array Expr := es.foldl (fun out e => if out.contains e then out else out.push e) #[]

/-- Use what is known for all keys and indexes for those that are mentioned. With
`near`, leave out facts about other lists and maps than those that are mentioned
and facts that say that something exists. With `deep`, use these also for what others
of them gave. Says whether it left out any. -/
def useKnown (given : Array Name) (ends : Array Expr) (near deep : Bool) : TacticM Bool := do
  let skipped ← IO.mkRef false
  let known ← IO.mkRef (#[] : Array Known)
  let used ← IO.mkRef (#[] : Array Expr)
  let count ← IO.mkRef 0
  let opposite ← IO.mkRef false
  -- The age of an index or a key: how many facts it took to get to it.
  let ages ← IO.mkRef (#[] : Array (Expr × Nat))
  let isTrue (e : Expr) := e.isConstOf ``True
  let mkImp (g x : Expr) : Expr := if isTrue g then x else .forallE `h g x .default
  let under (g : Expr) (use : Option Expr → MetaM Expr) : MetaM Expr := if isTrue g then use none else
    withLocalDeclD `h g fun h => do mkLambdaFVars #[h] (← use (some h))
  let app (p : Expr) (h : Option Expr) : Expr := match h with | some h => mkApp p h | none => p
  -- Add `proof : guard → fact`.
  let rec add (fuel : Nat) (guard fact proof : Expr) (age : Nat) : TacticM Unit := do
    let fuel + 1 := fuel | return
    let fact ← withMainContext <| instantiateMVars fact.headBeta
    let fact := fact.consumeMData
    -- Leave out a condition that is known, and a fact with one that is known to be false.
    if let .forallE _ c rest _ := fact then
      if !rest.hasLooseBVars && !quantified c then
        if let some h ← simply? c then
          return ← add fuel guard rest (← withMainContext <| under guard fun g => return mkApp (app proof g) h) age
        if (← simply? (mkNot c)).isSome then return
    if !quantified fact then
      -- `a → b` says that `a` is false if `b` is.
      if !fact.isArrow && !isTrue guard then
        if let some h ← simply? (mkNot fact) then
          learn (return .lam `h guard (mkApp h (mkApp proof (.bvar 0))) .default)
          evalTactic (← `(tactic| try simp only [Classical.not_and_iff_not_or_not, Bool.not_eq_true, Bool.not_eq_false] at *))
          return
      learn (mkExpectedTypeHint proof (mkImp guard fact))
      return
    match fact.getAppFnArgs with
    | (``And, #[a, b]) =>
      for (x, l) in [(a, ``And.left), (b, ``And.right)] do
        let p ← withMainContext <| under guard fun h => return mkApp3 (mkConst l) a b (app proof h)
        add fuel guard x p age
      return
    | (``Or, #[a, b]) =>
      -- The part without quantifiers is the condition.
      let (a, b, proof) ← withMainContext do
        if !quantified a then return (a, b, proof) else
        let p ← under guard fun h => mkAppM ``Or.symm #[app proof h]
        return (b, a, p)
      if quantified a then
        let p := mkApp4 (mkConst ``some_either) guard a b (← withMainContext <| if isTrue guard then withLocalDeclD `h guard fun h => mkLambdaFVars #[h] proof else pure proof)
        learn (pure p)
        let d := (← getMainDecl).lctx.lastDecl.get!
        let #[s] ← (← getMainGoal).cases d.fvarId | return
        let #[s] ← s.mvarId.cases s.fields[1]!.fvarId! | return
        replaceMainGoal [s.mvarId]
        for (h, x) in s.fields.zip #[a, b] do
          let .forallE _ g _ _ := ← withMainContext do instantiateMVars (← inferType h) | return
          add fuel g x h age
        return
      let same := mkApp2 (mkConst ``or_imp') a b
      let fact' := Expr.forallE `h (mkNot a) b .default
      let p ← withMainContext <| under guard fun h => mkEqMP same (app proof h)
      return ← add fuel guard fact' p age
    | (``Among, #[lo, hi, Q]) =>
      let p := mkApp5 (mkConst ``some_each) guard lo hi Q (← withMainContext <| if isTrue guard then withLocalDeclD `h guard fun h => mkLambdaFVars #[h] proof else pure proof)
      learn (pure p)
      let d := (← getMainDecl).lctx.lastDecl.get!
      let #[s] ← (← getMainGoal).cases d.fvarId | return
      replaceMainGoal [s.mvarId]
      let (j, h) := (s.fields[0]!, s.fields[1]!)
      ages.modify (·.push (j, age))
      -- `h : guard → lo ≤ j ∧ j < hi ∧ Q j`
      withMainContext do
        let (.forallE _ _ body _) := (← instantiateMVars (← inferType h)) | return
        let p ← under guard fun g => return mkApp h (g.getD (mkConst ``True.intro))
        add fuel guard body p age
      replaceMainGoal [← (← getMainGoal).tryClear h.fvarId!]
      return
    | (``Exists, #[_, P]) =>
      unless isTrue guard do return
      learn (pure proof)
      let d := (← getMainDecl).lctx.lastDecl.get!
      let #[s] ← (← getMainGoal).cases d.fvarId | return
      replaceMainGoal [s.mvarId]
      let (x, h) := (s.fields[0]!, s.fields[1]!)
      ages.modify (·.push (x, age))
      add fuel guard (P.beta #[x]) h age
      return
    | (``Each, _) | (``Keys, _) | (``Pairs, _) => do let o ← opposite.get; known.modify (·.push ⟨guard, fact, proof, age, o⟩)
    | _ =>
      let turn (lemma_ : Expr → MetaM Expr) : TacticM Unit := do
        let p ← withMainContext <| under guard fun h => do lemma_ (app proof h)
        let type ← withMainContext <| instantiateMVars (← inferType p)
        add fuel guard (if isTrue guard then type else type.bindingBody!) p age
      if let some x := fact.not? then
        match x.getAppFnArgs with
        | (``Each, _) => return ← turn fun h => do mkEqMP (← mkAppOptM ``not_each (x.getAppArgs.map some)) h
        | (``Among, _) => return ← turn fun h => do mkEqMP (← mkAppOptM ``not_among (x.getAppArgs.map some)) h
        | (``And, _) => return ← turn fun h => mkAppM ``either_of_not_and #[h]
        | (``Not, _) => return ← turn fun h => mkAppM ``of_not_not' #[h]
        | _ => return
      let .forallE _ c rest _ := fact | return
      if rest.hasLooseBVars then return
      if quantified c then return ← turn fun h => mkAppM ``either_of_implies #[h]
      if isTrue guard then return ← add fuel c rest proof age
      let both := mkAnd guard c
      let p ← withMainContext <| withLocalDeclD `h both fun h => do
        mkLambdaFVars #[h] (mkApp (mkApp proof (mkApp3 (mkConst ``And.left) guard c h)) (mkApp3 (mkConst ``And.right) guard c h))
      add fuel both rest p age
  -- Take the facts out of the context.
  for d in (← withMainContext getLCtx).decls.toArray.reduceOption do
    if d.isImplementationDetail then continue
    let type ← withMainContext <| instantiateMVars d.type
    unless ← withMainContext (isProp type) do continue
    if quantified type || type.isAppOf ``Exists then
      opposite.set (!given.contains d.userName)
      add 12 (mkConst ``True) type d.toExpr 0
  let mut all := true
  if near then
    let terms := (← allTerms).filter (!·.hasLooseBVars)
    let mentioned := terms.filterMap fun e =>
      if e.isAppOfArity ``GetElem?.getElem? 7 then some (e.getArg! 5) else if e.isAppOfArity ``List.lookup 5 then some (e.getArg! 4) else none
    let (some_, others) := (← known.get).partition fun k => !exists_ k.fact && (insideOf k.fact).all fun e =>
      if e.isAppOfArity ``GetElem?.getElem? 7 then mentioned.contains (e.getArg! 5) || (e.getArg! 5).hasLooseBVars
      else if e.isAppOfArity ``List.lookup 5 then mentioned.contains (e.getArg! 4) || (e.getArg! 4).hasLooseBVars else true
    all := others.isEmpty
    known.set some_
  let ageOf (e : Expr) : TacticM Nat := do
    return (← ages.get).foldl (fun m (x, a) => if e == x || (e.hasFVar && x.isFVar && e.containsFVar x.fvarId!) then max m a else m) 0
  for _ in [0:4] do
    let mut new := false
    let terms := (← allTerms).filter (!·.hasLooseBVars)
    let places := terms.filterMap fun e => if e.isAppOfArity ``GetElem?.getElem? 7 then some (e.getArg! 5, e.getArg! 6) else none
    -- An index of the list that a map has for a key is also one of the list for an equal key.
    let groups := dedupeTerms (terms.filter fun e => e.isAppOfArity ``Option.getD 3 && e.appFn!.appFn!.appArg!.isAppOf ``List && (e.getArg! 1).isAppOfArity ``List.lookup 5)
    let mut places := places
    if groups.size > 1 then
      for (l, i) in places do
        unless groups.contains l do continue
        let (m, k) := ((l.getArg! 1).getArg! 4, (l.getArg! 1).getArg! 3)
        for l' in groups do
          let (m', k') := ((l'.getArg! 1).getArg! 4, (l'.getArg! 1).getArg! 3)
          if l' == l || m' != m || places.contains (l', i) then continue
          if (← simply? (← withMainContext <| mkEq k k')).isSome || (← simply? (← withMainContext <| mkEq k' k)).isSome then places := places.push (l', i)
    let last ← withMainContext <| ends.mapM fun l => return (l, ← mkAppM ``List.length #[l])
    let looks := terms.filterMap fun e => if e.isAppOfArity ``List.lookup 5 then some (e.getArg! 4, e.getArg! 3) else none
    -- Those that give nothing new come first, because they decide the conditions of the others.
    let (old, more) := (← known.get).partition fun k => !exists_ k.fact
    for k in old ++ more do
      let args : Array (Array Expr) := match k.fact.getAppFnArgs with
        | (``Each, #[_, _, .lam _ _ Q _]) =>
          let lists := listsAt Q 0
          -- Only what says something about the longer list needs the place after the shorter one.
          let places := if (Q.find? (·.isAppOfArity ``ite 5)).isSome then places ++ last else places
          (places.filterMap fun (l, i) => if lists.contains l then some #[i] else none)
        | (``Keys, #[_, .lam _ _ P _]) =>
          let maps := mapsAt P 0
          (looks.filterMap fun (m, x) => if maps.contains m then some #[x] else none)
        | (``Pairs, #[_, .lam _ _ (.lam _ _ Q _) _]) =>
          let first := listsAt Q 1
          let is := places.filterMap fun (l, i) => if first.contains l then some i else none
          is.flatMap fun i => is.filterMap fun j => if i == j then none else some #[i, j]
        | _ => #[]
      for xs in args do
        if (← count.get) ≥ 60 then break
        let id := mkAppN k.proof xs
        if (← used.get).contains id then continue
        let mut age := k.age
        for x in xs do age := max age (← ageOf x)
        -- A fact that says that something exists gives new indexes, which could go on forever.
        let most := if !exists_ k.fact then 2 else if k.opposite then 1 else 0
        if age > (if deep then most + 1 else most) then
          skipped.set true
          continue
        used.modify (·.push id)
        count.modify (· + 1)
        new := true
        let p ← withMainContext <| under k.guard fun h => return mkAppN (app k.proof h) xs
        let fact ← withMainContext do
          let int (x : Expr) := mkAppOptM ``Nat.cast #[mkConst ``Int, none, x]
          match k.fact.getAppFnArgs with
          | (``Each, #[lo, hi, Q]) => do
            let j ← int xs[0]!
            return mkImp (← mkAppM ``LE.le #[lo, j]) (mkImp (← mkAppM ``LT.lt #[j, hi]) (Q.beta xs))
          | (``Keys, #[_, P]) => return P.beta xs
          | (``Pairs, #[hi, Q]) => return mkImp (← mkAppM ``LT.lt #[xs[0]!, xs[1]!]) (mkImp (← mkAppM ``LT.lt #[← int xs[1]!, hi]) (Q.beta xs))
          | _ => throwError "no fact"
        opposite.set k.opposite
        -- A fact about a list that a map has for some key gives nothing new before it is used for an index.
        let still := k.fact.isAppOf ``Keys && fact.isAppOf ``Each
        add 12 k.guard fact p (if exists_ k.fact && !still then age + 1 else age)
    unless new do break
  clearFacts fun d => do
    let t ← instantiateMVars d.type
    return (← isProp t) && (quantified t || t.isAppOf ``Exists || (t.isForall && !t.isArrow))
  if near then return all
  return !(← skipped.get)

/-- Take apart what is known at once. -/
elab "split_known" : tactic => do
  repeat
    let some d := (← getMainDecl).lctx.decls.toArray.reduceOption.find? fun d => !d.isImplementationDetail && d.type.isAppOfArity ``And 2 | break
    let #[s] ← (← getMainGoal).cases d.fvarId | break
    replaceMainGoal [s.mvarId]

/-- Say what is known without looking at the hypotheses. -/
elab "ground_facts" : tactic => do
  let mut seen := #[]
  -- An index can be the one that the pass looks at.
  let reads := (← allTerms).filterMap fun e => if e.isAppOfArity ``GetElem?.getElem? 7 && !e.hasLooseBVars then some (e.getArg! 5, e.getArg! 6) else none
  for (l, j) in reads do
    for (l', i) in reads do
      unless j.isFVar && l == l' && i.isAppOf ``Int.toNat && !seen.contains (mkApp i j) do continue
      seen := seen.push (mkApp i j)
      if (← simply? (← withMainContext <| mkAppM ``LT.lt #[j, i])).isNone then learn (mkAppM ``places #[j, i])
  let terms ← allTerms
  -- Whether a map has a key matters only if something else says it of that map.
  let asked := terms.filterMap fun e => if e.isAppOfArity ``Option.isSome 2 && (e.getArg! 1).isAppOfArity ``List.lookup 5 then some ((e.getArg! 1).getArg! 4) else none
  for e in terms do
    if e.hasLooseBVars || seen.contains e then continue
    seen := seen.push e
    if e.isAppOfArity ``Int.toNat 1 then
      match ← linear? (← withMainContext <| mkAppM ``LE.le #[toExpr (0 : Int), e.appArg!]) with
      | some h => replaceBy (mkAppM ``Int.toNat_of_nonneg #[h])
      | none => learn (mkAppM ``place_cast #[e.appArg!])
    if let some (m, d, i) := visitedKey? e then if asked.contains m then learn (mkAppM ``key_present #[m, d, i])
    if e.isAppOfArity ``Option.getD 3 && (e.getArg! 1).isAppOfArity ``List.lookup 5 then
      let look := e.getArg! 1
      unless asked.contains (look.getArg! 4) do continue
      learn (mkAppM ``get_absent #[look.getArg! 4, look.getArg! 3, e.appArg!])

/-- Replace the results of sums that cannot wrap around by the sums. The first
time, leave out those that use what a map has. -/
def unwrapSums (looks : Bool) : TacticM Unit := do
  let mut seen := #[]
  for _ in [0:12] do
    let some e := (← allTerms).find? fun e => e.isAppOfArity ``BitVec.toInt 2 && e.appArg!.isAppOfArity ``BitVec.ofInt 2 &&
        !e.hasLooseBVars && !seen.contains e && (looks || (e.find? (·.isAppOf ``List.lookup)).isNone)
      | break
    seen := seen.push e
    let (w, x) := (e.appArg!.getArg! 0, e.appArg!.appArg!)
    let some n := w.nat? | continue
    if n == 0 then continue
    let most : Int := 2 ^ (n - 1)
    let some h ← linear? (← withMainContext do return mkAnd (← mkAppM ``LE.le #[toExpr (-most), x]) (← mkAppM ``LT.lt #[x, toExpr most])) | continue
    replaceBy do
      let type ← inferType h
      let (a, b) := (type.appFn!.appArg!, type.appArg!)
      let power ← mkAppM ``HPow.hPow #[toExpr (2 : Int), ← mkAppM ``HSub.hSub #[w, toExpr (1 : Nat)]]
      let lo ← mkExpectedTypeHint (mkApp3 (mkConst ``And.left) a b h) (← mkAppM ``LE.le #[← mkAppM ``Neg.neg #[power], x])
      let hi ← mkExpectedTypeHint (mkApp3 (mkConst ``And.right) a b h) (← mkAppM ``LT.lt #[x, power])
      return mkApp5 (mkConst ``toInt_wrap) w x (← mkDecideProof (← mkAppM ``LT.lt #[toExpr (0 : Nat), w])) lo hi

elab "unwrap_places" : tactic => unwrapSums false
elab "unwrap_values" : tactic => unwrapSums true

/-- The variable of type Bool in `b = true` or `b = false`. -/
def flag? (e : Expr) : Option Expr := do
  let (_, b, v) ← e.eq?
  if b.isFVar && (v.isConstOf ``Bool.true || v.isConstOf ``Bool.false) then some b else none

/-- Say `b = false` instead of `¬ b = true` if something else has that as its condition. -/
elab "flag_facts" : tactic => do
  repeat
    let decls := (← withMainContext getLCtx).decls.toArray.reduceOption.filter (!·.isImplementationDetail)
    let conditions := decls.filterMap fun d => if d.type.isArrow && (flag? d.type.bindingDomain!).isSome then some d.type.bindingDomain! else none
    if conditions.isEmpty then return
    let some (d, b, v) := decls.findSome? fun d => do
        let (α, b, v) ← d.type.not?.bind (·.eq?)
        let same (w : Name) := conditions.contains (mkApp3 (mkConst ``Eq [1]) α b (mkConst w))
        if v.isConstOf ``Bool.true && same ``Bool.false then some (d, b, true)
        else if v.isConstOf ``Bool.false && same ``Bool.true then some (d, b, false) else none
      | return
    learn (return mkApp2 (mkConst (if v then ``eq_false_of_ne_true else ``eq_true_of_ne_false)) b d.toExpr)
    replaceMainGoal [← (← getMainGoal).clear d.fvarId]

/-- Name the keys and indexes that are known to exist, and look at each case of
what a pass wrote separately: a key can be the new one, and an index the last. -/
partial def splitCases (fuel : Nat) : TacticM Unit := do
  evalTactic (← `(tactic| plain_maps))
  if (← getGoals).isEmpty then return
  repeat
    let some d := (← getMainDecl).lctx.decls.toArray.reduceOption.find? fun d => !d.isImplementationDetail &&
      (d.type.isAppOfArity ``Among 3 || d.type.isAppOfArity ``And 2 || d.type.isAppOfArity ``Exists 2) | break
    if d.type.isAppOf ``Among then
      let h ← withMainContext do mkExpectedTypeHint d.toExpr (← unfoldDefinition d.type)
      learn (pure h)
      replaceMainGoal [← (← getMainGoal).tryClear d.fvarId]
      continue
    let #[s] ← (← getMainGoal).cases d.fvarId | break
    replaceMainGoal [s.mvarId]
  let fuel + 1 := fuel | return
  let facts ← withMainContext do
    (← getLCtx).foldlM (init := #[]) fun out d => do
      if d.isImplementationDetail then return out
      let t ← instantiateMVars d.type
      return if quantified t || t.isForall then out else out.push (d.fvarId, t)
  -- A disjunction, or the condition of an `if`.
  let case? : Option (Except FVarId Expr) := facts.findSome? fun (h, t) =>
    if t.isAppOfArity ``Or 2 then some (.error h) else
    match t.find? (fun e => e.isAppOfArity ``ite 5 && !e.hasLooseBVars) with
    | some e => some (.ok (e.getArg! 1))
    | none => none
  -- Which list a map has for some key, in a fact about all of its elements.
  let case? ← if case?.isSome then pure case? else withMainContext do
    let types ← (← getLCtx).decls.toArray.reduceOption.mapM fun d => do
      if d.isImplementationDetail then return none else return some (← instantiateMVars d.type)
    return types.findSome? fun t => do
      let t ← t
      guard (quantified t)
      let e ← t.find? fun e => e.isAppOfArity ``ite 5 && (e.getArg! 0).isAppOf ``List && !e.hasLooseBVars
      return .ok (e.getArg! 1)
  -- An index that can be the one that the pass looks at.
  let case? ← if case?.isSome then pure case? else do
    let terms := (← allTerms).filterMap fun e => if e.isAppOfArity ``GetElem?.getElem? 7 && !e.hasLooseBVars then some (e.getArg! 5, e.getArg! 6) else none
    let mut found := none
    for (l, j) in terms do
      unless j.isFVar && found.isNone do continue
      for (l', i) in terms do
        unless l == l' && i.isAppOf ``Int.toNat && found.isNone do continue
        let same ← withMainContext <| mkEq j i
        if (← simply? same).isNone && (← simply? (mkNot same)).isNone then found := some (Except.ok same)
    pure found
  let some case := case? | return
  let gs ← match case with
    | .error h => do pure ((← (← getMainGoal).cases h).toList.map (·.mvarId))
    | .ok c => do
      let c ← withMainContext <| Term.exprToSyntax c
      evalTactic (← `(tactic| by_cases h : $c))
      getGoals
  let mut left := []
  for g in gs do
    setGoals [g]
    let some d := (← g.getDecl).lctx.lastDecl | continue
    if case matches .ok _ then
      let h ← g.withContext <| Term.exprToSyntax d.toExpr
      evalTactic (← if (← instantiateMVars d.type).consumeMData.isAppOf ``Not then `(tactic| (try simp only [if_neg $h] at *)) else `(tactic| (try simp only [if_pos $h] at *)))
    if (← getGoals).isEmpty then continue
    -- Use one name for what is equal.
    if let some (_, a, b) := (← instantiateMVars d.type).eq? then
      if a.isFVar || b.isFVar then evalTactic (← `(tactic| subst_vars))
    evalTactic (← `(tactic| try (exfalso; omega)))
    if (← getGoals).isEmpty then continue
    splitCases fuel
    left := left ++ (← getGoals)
  setGoals left

/-- Say how the counts differ that are mentioned: how much one more index adds. -/
def tallyFacts : TacticM Unit := do
  let mut seen : Array Expr := #[]
  for e in ← allTerms do
    if e.isAppOfArity ``tally 5 && !e.hasLooseBVars && !seen.contains e then seen := seen.push e
  let plainly (h : MetaM Expr) : MetaM Expr := do
    let h ← h
    mkExpectedTypeHint h (← Core.betaReduce (← instantiateMVars (← inferType h)))
  for e in seen do learn (mkAppM ``tally_range (e.getAppArgs[1:].toArray))
  for a in seen do
    for b in seen do
      if a == b || a.getArg! 2 != b.getArg! 2 || a.getArg! 3 != b.getArg! 3 then continue
      let (x, y, rest) := (a.getArg! 1, b.getArg! 1, #[a.getArg! 2, a.getArg! 3])
      if seen.idxOf a < seen.idxOf b then
        if let some h ← simply? (← withMainContext <| mkEq x y) then
          learn (mkAppM ``tally_same (rest ++ #[a.appArg!, h]))
          continue
      let zero := toExpr (0 : Int)
      if let some h ← linear? (← withMainContext do return mkAnd (← mkAppM ``LE.le #[zero, x]) (← mkEq y (← mkAppM ``HAdd.hAdd #[x, toExpr (1 : Int)]))) then
        for k in if a.appArg! == b.appArg! then #[a.appArg!] else #[a.appArg!, b.appArg!] do learn (plainly (mkAppM ``tally_up (rest ++ #[k, h])))
elab "tally_facts" : tactic => tallyFacts

def closeMaps (deep : Bool) : TacticM Unit := do
  evalTactic (← `(tactic| intros))
  let given ← withMainContext do return (← getLCtx).decls.toArray.reduceOption.map (·.userName)
  evalTactic (← `(tactic| (refine Classical.byContradiction fun wrong => ?_; flag_facts; try subst_vars)))
  -- What is true for one of several loops can say what a variable is.
  evalTactic (← `(tactic| try ((simp only [forall_const, true_implies, false_implies, Bool.true_eq_false, Bool.false_eq_true] at *); try subst_vars)))
  if (← getGoals).isEmpty then return
  evalTactic (← `(tactic| unwrap_places))
  let ends ← appended
  splitCases 5
  -- Gives none if there is nothing more to try, and otherwise whether it worked.
  let attempt (g : MVarId) (near deep : Bool) : TacticM (Option Bool) := do
    setGoals [g]
    let saved ← saveState
    let all ← try useKnown given ends near deep catch _ => pure near
    -- If this uses all that is known, there is no second attempt.
    if near && all then
      restoreState saved
      return some false
    let done ← try
        evalTactic (← if near then `(tactic| (plain_maps <;> tally_facts <;> unwrap_values <;> ground_facts <;> first | (exfalso; omega) | grind +splitImp (splits := 24) only))
          else `(tactic| (plain_maps <;> tally_facts <;> unwrap_values <;> ground_facts <;> first
            | (exfalso; omega)
            | grind +splitImp (splits := 24) only
            | ((try element_ranges); add_facts; first | (exfalso; omega) | grind +splitImp (splits := 24) only))))
        pure true
      catch _ => pure false
    if done then return some true
    restoreState saved
    return if !near && all then none else some false
  for g in ← getGoals do
    if (← attempt g true false) == some true then continue
    match ← attempt g false false with
    | some true => continue
    | none => throwError "the maps do not say this"
    | _ => unless deep && (← attempt g false true) == some true do throwError "the maps do not say this"
  setGoals []

/-- Prove a fact about maps and lists from others. -/
elab "map_rule" : tactic => closeMaps false
/-- The same with a longer search. -/
elab "map_rule_deep" : tactic => closeMaps true
end RuleLoop
