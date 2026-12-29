import RuleMaps
import RuleSplit
import RuleFold
import RuleTrim
import RuleBuilt
import RuleSort

/- Automatic proofs for Go rules that contain loops or call functions that do.

   For every loop, a proof needs facts that hold before every pass and a number
   that gets smaller on every pass, so that the loop ends. This module guesses
   both from the code. It starts with many facts and drops every one that it
   cannot prove from the others until nothing changes. A wrong guess therefore
   costs time and proves nothing.
   A rule that compares two loops needs facts about both, such as that two
   counters are equal. These hold when the loops take turns, one pass each, so
   that both are at the same element. When one of them ends early, the other one
   goes on by itself.
   docs/rules.md says which rules this settles. -/
namespace RuleLoop
open Lean Meta Elab Tactic RuleArithmetic

/-! ### What a proof about loops consists of -/

/-- What one pass of a loop does. -/
inductive Out (S R : Type) where
  | next (state : S)
  | done (result : R)
  | bad

/-- The loop with the passes `M` gets from the state `s` to the result `r`, and
the facts `C` hold before every pass. -/
inductive Reaches {S R : Type} (M : S → Out S R) (C : S → Prop) (r : R) : S → Prop where
  | done {s} : C s → M s = .done r → Reaches M C r s
  | next {s s'} : C s → M s = .next s' → Reaches M C r s' → Reaches M C r s

theorem Reaches.now {S R : Type} {M : S → Out S R} {C : S → Prop} {r : R} {s : S} : Reaches M C r s → C s
  | .done h _ | .next h _ _ => h

theorem Reaches.same {S R : Type} {M N : S → Out S R} (e : ∀ s, M s = N s) {C : S → Prop} {r : R} {s : S}
    (h : Reaches M C r s) : Reaches N C r s := by
  rwa [show M = N from funext e] at h

theorem same_ite {α β γ : Type} (f : α → γ) (g : β → γ) {c d : Prop} [Decidable c] [Decidable d] {a b : α} {a' b' : β}
    (e : c = d) (yes : f a = g a') (no : f b = g b') : f (if c then a else b) = g (if d then a' else b') := by
  subst e
  by_cases h : c
  · rwa [if_pos h, if_pos h]
  · rwa [if_neg h, if_neg h]

/-- With enough fuel, `run` returns `x`. -/
def Ends {α : Type} (run : Nat → α) (x : α) : Prop := ∃ n, ∀ f, n ≤ f → run f = x

theorem Ends.const {α : Type} (x : α) : Ends (fun _ => x) x := ⟨0, fun _ _ => rfl⟩

theorem Ends.enough {α : Type} {run : Nat → α} {x : α} {n : Nat} (h : ∀ f, n ≤ f → run f = x) : Ends run x := ⟨n, h⟩

theorem Ends.step {α β : Type} {a : Nat → α} {x : α} (C : α → Nat → β) {y : β}
    (h : Ends a x) (k : Ends (fun f => C x f) y) : Ends (fun f => C (a f) f) y := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := k
  exact ⟨max n m, fun f hf => by
    have := hm f (by omega)
    simp only [hn f (by omega)]; exact this⟩

theorem Ends.swap {α β : Type} {a b : Nat → α} (C : α → Nat → β) {y : β}
    (h : ∀ f, a f = b f) (k : Ends (fun f => C (b f) f) y) : Ends (fun f => C (a f) f) y := by
  obtain ⟨m, hm⟩ := k
  exact ⟨m, fun f hf => by have := hm f hf; simp only [h f]; exact this⟩

theorem Ends.unique {α : Type} {run : Nat → α} {x y : α} (h : Ends run x) (k : Ends run y) : x = y := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := k
  exact (hn (max n m) (by omega)).symm.trans (hm (max n m) (by omega))

/-- A function that always gives a result is a function to that result. -/
theorem results {A R : Type} {P : A → R → Prop} (h : ∀ a, ∃ r, P a r) : ∃ f : A → R, ∀ a, P a (f a) :=
  ⟨fun a => (h a).choose, fun a => (h a).choose_spec⟩

/-- The same if the function is only known to give a result for some inputs. -/
theorem results_if {G : Prop} {R : Type} [Inhabited R] {P : R → Prop} (h : G → ∃ r, P r) : ∃ r, G → P r := by
  by_cases g : G
  · obtain ⟨r, h⟩ := h g
    exact ⟨r, fun _ => h⟩
  · exact ⟨default, fun h => absurd h g⟩

theorem Ends.exists {α : Type} {run : Nat → α} {x y : α} (h : Ends run x) (e : x = y) : ∃ f, run f = y := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, e ▸ hn n (Nat.le_refl n)⟩

/-- What the generated `run` returns, given that a pass is `step'` with enough fuel. -/
theorem link {Step S R : Type} (view : Step → Out S R) (step : Nat → S → Step) (step' : S → Step)
    (run : Nat → Nat → S → Step) (last : R → Step)
    (same : ∀ s, Ends (fun b => step b s) (step' s))
    (onNext : ∀ b f s s', view (step b s) = .next s' → run b (f + 1) s = run b f s')
    (onDone : ∀ b f s r, view (step b s) = .done r → run b (f + 1) s = last r)
    {C : S → Prop} {s : S} {r : R} (h : Reaches (fun s => view (step' s)) C r s) :
    Ends (fun f => run f f s) (last r) := by
  suffices ∃ n, ∀ b f, n ≤ b → n ≤ f → run b f s = last r from
    this.elim fun n hn => ⟨n, fun f hf => hn f f hf hf⟩
  induction h with
  | @done s _ h =>
    obtain ⟨n, hn⟩ := same s
    refine ⟨n + 1, fun b f hb hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    exact onDone b f s r (by rw [show step b s = step' s from hn b (by omega)]; exact h)
  | @next s s' _ h _ ih =>
    obtain ⟨n, hn⟩ := same s
    obtain ⟨m, hm⟩ := ih
    refine ⟨max n m + 1, fun b f hb hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [onNext b f s s' (by rw [show step b s = step' s from hn b (by omega)]; exact h)]
    exact hm b f (by omega) (by omega)

/-- The same if `step'` is only the pass for states with `I`, which every pass keeps. -/
theorem link_kept {Step S R : Type} (view : Step → Out S R) (step : Nat → S → Step) (step' : S → Step)
    (run : Nat → Nat → S → Step) (last : R → Step)
    (I : S → Prop) (same : ∀ s, I s → Ends (fun b => step b s) (step' s)) (keeps : ∀ s s', view (step' s) = .next s' → I s')
    (onNext : ∀ b f s s', view (step b s) = .next s' → run b (f + 1) s = run b f s')
    (onDone : ∀ b f s r, view (step b s) = .done r → run b (f + 1) s = last r)
    {C : S → Prop} {s : S} {r : R} (h : Reaches (fun s => view (step' s)) C r s) (start : I s) :
    Ends (fun f => run f f s) (last r) := by
  suffices ∃ n, ∀ b f, n ≤ b → n ≤ f → run b f s = last r from
    this.elim fun n hn => ⟨n, fun f hf => hn f f hf hf⟩
  induction h with
  | @done s _ h =>
    obtain ⟨n, hn⟩ := same s start
    refine ⟨n + 1, fun b f hb hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    exact onDone b f s r (by rw [show step b s = step' s from hn b (by omega)]; exact h)
  | @next s s' _ h _ ih =>
    obtain ⟨n, hn⟩ := same s start
    obtain ⟨m, hm⟩ := ih (keeps s s' h)
    refine ⟨max n m + 1, fun b f hb hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [onNext b f s s' (by rw [show step b s = step' s from hn b (by omega)]; exact h)]
    exact hm b f (by omega) (by omega)

/-- A pass goes on with the facts `I` still true and `m` smaller, or ends. -/
def Good {S R : Type} (I : S → Prop) (m : S → Nat) (s : S) : Out S R → Prop
  | .next s' => I s' ∧ m s' < m s
  | .done _ => True
  | .bad => False

theorem ends {S R : Type} (M : S → Out S R) (I : S → Prop) (m : S → Nat)
    (pass : ∀ s, I s → Good I m s (M s)) (s : S) (h : I s) : ∃ r, Reaches M I r s := by
  suffices ∀ k s, m s < k → I s → ∃ r, Reaches M I r s from this _ s (Nat.lt_succ_self _) h
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro s hk hs
    have h := pass s hs
    cases e : M s with
    | next s' =>
      rw [e] at h
      obtain ⟨r, hr⟩ := ih s' (by have := h.2; omega) h.1
      exact ⟨r, .next hs e hr⟩
    | done r => exact ⟨r, .done hs e⟩
    | bad => rw [e] at h; exact h.elim

/-- Before a pass, what holds after it and at the end is true as well. -/
def Back {S R : Type} (C : S → Prop) (r : R) (P : S → Prop) (s : S) : Out S R → Prop
  | .next s' => C s' → P s' → P s
  | .done x => x = r → P s
  | .bad => True

theorem back {S R : Type} (M : S → Out S R) (C : S → Prop) {s : S} {r : R} (P : S → Prop)
    (pass : ∀ s, C s → Back C r P s (M s)) (run : Reaches M C r s) : Reaches M (fun s => C s ∧ P s) r s := by
  induction run with
  | done h e => have := pass _ h; rw [e] at this; exact .done ⟨h, this rfl⟩ e
  | next h e _ ih => have := pass _ h; rw [e] at this; exact .next ⟨h, this ih.now.1 ih.now.2⟩ e ih

/-- What follows from the facts before a pass is true before every pass. -/
theorem more {S R : Type} (M : S → Out S R) (C : S → Prop) {s : S} {r : R} (P : S → Prop)
    (h : ∀ s, C s → P s) (run : Reaches M C r s) : Reaches M (fun s => C s ∧ P s) r s := by
  induction run with
  | done c e => exact .done ⟨c, h _ c⟩ e
  | next c e _ ih => exact .next ⟨c, h _ c⟩ e ih

/-- What every pass keeps is true before every pass. -/
theorem kept {S R : Type} (M : S → Out S R) (C : S → Prop) {s : S} {r : R} (I P : S → Prop)
    (pass : ∀ s, C s → I s → ∀ s', M s = .next s' → C s' → I s') (says : ∀ s, I s → P s) (run : Reaches M C r s) (h : I s) :
    Reaches M (fun s => C s ∧ P s) r s := by
  induction run with
  | done c e => exact .done ⟨c, says _ h⟩ e
  | next c e rest ih => exact .next ⟨c, says _ h⟩ e (ih (pass _ c h _ e rest.now))

/-- A pass keeps the facts `I`, or ends with `r` and then `G` is true. -/
def Keeps {S R : Type} (C : S → Prop) (r : R) (I : S → Prop) (G : Prop) : Out S R → Prop
  | .next s => C s → I s
  | .done x => x = r → G
  | .bad => True

theorem Keeps.next {S R : Type} {C : S → Prop} {r : R} {I : S → Prop} {G : Prop} {x : Out S R} (h : Keeps C r I G x) :
    ∀ s', x = .next s' → C s' → I s' := by
  intro s' e; subst e; exact h

theorem alone {S R : Type} (M : S → Out S R) (C : S → Prop) {s : S} {r : R} (I : S → Prop) (G : Prop)
    (pass : ∀ s, C s → I s → Keeps C r I G (M s)) (run : Reaches M C r s) (h : I s) : G := by
  induction run with
  | done c e => have := pass _ c h; rw [e] at this; exact this rfl
  | next c e rest ih => have := pass _ c h; rw [e] at this; exact ih (this rest.now)

/-- Two loops do one pass each. `I` holds while both go on, `J` once only the
second one does, and `K` once only the first one does. -/
def Both {S R T Q : Type} (C : S → Prop) (D : T → Prop) (r : R) (q : Q) (I : S → T → Prop) (J : T → Prop)
    (K : S → Prop) (G : Prop) : Out S R → Out T Q → Prop
  | .next s, .next t => C s → D t → I s t
  | .done x, .next t => x = r → D t → J t
  | .next s, .done y => y = q → C s → K s
  | .done x, .done y => x = r → y = q → G
  | _, _ => True

theorem together {S R T Q : Type} (M : S → Out S R) (N : T → Out T Q) (C : S → Prop) (D : T → Prop)
    {s : S} {r : R} {t : T} {q : Q} (I : S → T → Prop) (J : T → Prop) (K : S → Prop) (G : Prop)
    (both : ∀ s t, C s → D t → I s t → Both C D r q I J K G (M s) (N t))
    (second : ∀ t, D t → J t → Keeps D q J G (N t))
    (first : ∀ s, C s → K s → Keeps C r K G (M s))
    (runM : Reaches M C r s) (runN : Reaches N D q t) (h : I s t) : G := by
  induction runM generalizing t with
  | done c e =>
    cases runN with
    | done d e' => have := both _ _ c d h; rw [e, e'] at this; exact this rfl rfl
    | next d e' rest => have := both _ _ c d h; rw [e, e'] at this; exact alone N D J G second rest (this rfl rest.now)
  | next c e rest ih =>
    cases runN with
    | done d e' => have := both _ _ c d h; rw [e, e'] at this; exact alone M C K G first rest (this rfl rest.now)
    | next d e' rest' => have := both _ _ c d h; rw [e, e'] at this; exact ih rest' (this rest.now rest'.now)

/-! ### What a loop has seen

A loop that goes through a list and stops at some element has seen that no
element before it was like that. -/

/-! ### The loop of strings.Split -/
section
open RuleSplit

abbrev State := Text × Int × List Text × Int

/-- The loop of Go's `genSplit`. -/
theorem runs (c : BitVec 8) (big : Nat) (M : State → Out State (List Text))
    (more : ∀ (s : Text) (i : Nat) (xs : List Text) (m : Int), (s.length : Int) < big → (i : Int) < m → m < big → i < xs.length → c ∈ s →
      M (s, (i : Int), xs, m) = .next (after c s, ((i + 1 : Nat) : Int), xs.set i (before c s), m))
    (last : ∀ (s : Text) (i : Nat) (xs : List Text) (m : Int), (s.length : Int) < big → (i : Int) ≤ m → m < big → i < xs.length → ¬ ((i : Int) < m ∧ c ∈ s) →
      M (s, (i : Int), xs, m) = .done ((xs.set i s).take (i + 1)))
    (s : Text) (m : Nat) (hs : (s.length : Int) < big) (hm : (m : Int) < big) :
    Reaches M (fun _ => True) (pieces c m s) (s, 0, List.replicate (m + 1) [], (m : Int)) := by
  suffices ∀ k s i xs, (s.length : Int) < big → i + k = m → xs.length = m + 1 →
      Reaches M (fun _ => True) (xs.take i ++ pieces c k s) (s, (i : Int), xs, (m : Int)) by
    simpa using this m s 0 (List.replicate (m + 1) []) hs (by omega) (by simp)
  intro k
  induction k with
  | zero =>
    intro s i xs hs hi hx
    refine .done trivial ?_
    rw [last s i xs m hs (by omega) hm (by omega) (by omega), List.take_succ]
    simp [pieces, show i < xs.length by omega, List.take_set_of_le]
  | succ k ih =>
    intro s i xs hs hi hx
    by_cases mem : c ∈ s
    · refine .next trivial (more s i xs m hs (by omega) hm (by omega) mem) ?_
      have size := (count_split c s mem).2
      have := ih (after c s) (i + 1) (xs.set i (before c s)) (by omega) (by omega) (by simpa using hx)
      rw [List.take_succ] at this
      simpa [pieces, mem, show i < xs.length by omega, List.take_set_of_le] using this
    · refine .done trivial ?_
      rw [last s i xs m hs (by omega) hm (by omega) (by simp [mem]), List.take_succ]
      simp [pieces, mem, show i < xs.length by omega, List.take_set_of_le]

theorem split_runs (c : BitVec 8) (M : State → Out State (List Text))
    (more : ∀ (s : Text) (i : Nat) (xs : List Text) (m : Int), (s.length : Int) < 4611686018427387904 → (i : Int) < m →
      m < 4611686018427387904 → i < xs.length → c ∈ s →
      M (s, (i : Int), xs, m) = .next (after c s, ((i + 1 : Nat) : Int), xs.set i (before c s), m))
    (last : ∀ (s : Text) (i : Nat) (xs : List Text) (m : Int), (s.length : Int) < 4611686018427387904 → (i : Int) ≤ m →
      m < 4611686018427387904 → i < xs.length → ¬ ((i : Int) < m ∧ c ∈ s) →
      M (s, (i : Int), xs, m) = .done ((xs.set i s).take (i + 1)))
    (s : Text) (m room : Nat) (limit : Int) (parts : List Text) (short : (s.length : Int) < 4611686018427387904)
    (small : m ≤ s.length) (hr : room = m + 1) (hl : limit = m) (hp : pieces c m s = parts) :
    Reaches M (fun _ => True) parts (s, 0, List.replicate room [], limit) := by
  subst hr hl hp
  exact runs c 4611686018427387904 M more last s m short (by omega)
end

/-! ### Facts about elements -/

theorem same_element {α : Type} (l : List α) (d : α) (i j : Nat) :
    ¬ i = j ∨ (l[i]?).getD d = (l[j]?).getD d := by
  by_cases h : i = j
  · exact .inr (by rw [h])
  · exact .inl h

theorem same_element_nat {w : Nat} (l : List (BitVec w)) (d : BitVec w) (i j : Nat) :
    ¬ i = j ∨ ((l[i]?).getD d).toNat = ((l[j]?).getD d).toNat := by
  by_cases h : i = j
  · exact .inr (by rw [h])
  · exact .inl h

/-! ### The keys of a map

A loop over a map visits `(m.map Prod.fst).eraseDups`. A lookup of another key
finds nothing, or that key is one of these. -/

theorem dedup_short {α : Type} [BEq α] : ∀ l : List α, l.eraseDups.length ≤ l.length
  | [] => by simp
  | b :: l => by
    have h : (l.filter fun c => !c == b).length ≤ l.length := List.length_filter_le _ _
    have := dedup_short (l.filter fun c => !c == b)
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    omega
termination_by l => l.length

theorem keys_short {α β : Type} [BEq α] (m : List (α × β)) :
    ((m.map Prod.fst).eraseDups.length : Int) ≤ (m.length : Int) := by
  have := dedup_short (m.map Prod.fst)
  rw [List.length_map] at this
  omega

theorem key_cases {α β : Type} [BEq α] [LawfulBEq α] (m : List (α × β)) (k d : α) :
    m.lookup k = none ∨ ∃ i : Int, 0 ≤ i ∧ i < ((m.map Prod.fst).eraseDups.length : Int) ∧
      k = ((m.map Prod.fst).eraseDups[i.toNat]?).getD d := by
  cases e : m.lookup k with
  | none => exact .inl rfl
  | some v =>
    refine .inr ?_
    have : k ∈ (m.map Prod.fst).eraseDups := mem_dedup.2 (lookup_isSome.1 (by rw [e]; rfl))
    obtain ⟨i, h, hk⟩ := List.getElem_of_mem this
    exact ⟨i, by omega, by omega, by simp [List.getElem?_eq_getElem h, hk]⟩

theorem absent_value {α β : Type} [BEq α] {m : List (α × β)} {k : α} (z : β)
    (h : m.lookup k = none) : (m.lookup k).getD z = z := by rw [h]; rfl

theorem absent {α β : Type} [BEq α] {m : List (α × β)} {k : α}
    (h : m.lookup k = none) : (m.lookup k).isSome = false := by rw [h]; rfl

theorem present_value {α β γ : Type} [BEq α] {m : List (α × β)} {k k' : α} (f : Option β → γ)
    (h : k = k') : f (m.lookup k) = f (m.lookup k') := by rw [h]

/-- A hypothesis that says `p` as it is written. Lean's own search also unfolds
numbers, and with large numbers this recurses so deeply that Lean stops. -/
def hypothesis? (p : Expr) : MetaM (Option FVarId) := do
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← instantiateMVars d.type) == p then return some d.fvarId
  return none

/-- The subterms of `e`, also those with variables that `e` binds. -/
def argsFirst' (e : Expr) : Array Expr := Id.run do
  let mut out := #[]
  let mut todo := #[e]
  while !todo.isEmpty do
    let e := todo.back!
    todo := todo.pop
    match e with
    | .app .. => out := out.push e; todo := todo ++ e.getAppArgs
    | .mdata _ e => todo := todo.push e
    | _ => pure ()
  return out

/-- Forget how a loop runs, which only `alone` and `together` can use, and what
only `edge_rule` can use, unless `edges` is set. -/
def forgetRuns (edges : Bool) : TacticM Unit := do
  let forget (d : LocalDecl) : Bool := d.userName == `vergo_fuel || d.type.isAppOf ``Reaches || d.type.getForallBody.isAppOf ``Ends ||
    (!edges && d.type.isAppOf ``RuleBuilt.Edge)
  let mut g ← RuleSort.forgetLists (← getMainGoal)
  repeat
    for d in (← g.getDecl).lctx do
      if forget d then g ← g.tryClear d.fvarId
    let some d := (← g.getDecl).lctx.decls.toArray.reduceOption.find? (·.type.isAppOfArity ``And 2) | break
    let #[s] ← g.cases d.fvarId | break
    g := s.mvarId
  replaceMainGoal [g]

elab "forget_runs" : tactic => forgetRuns false
elab "keep_edges" : tactic => forgetRuns true

/-- `e` with `z` for `part`. -/
def put (e part z : Expr) : Expr := e.replace fun x => if x == part then some z else none

/-- Two elements of one list: use one name for both if their indexes are equal,
and otherwise say that they are equal when their indexes are. -/
elab "same_elements" : tactic => do
  let mut seen : Array Expr := #[]
  for e in ← allTerms do
    let (``Option.getD, #[_, get, d]) := e.getAppFnArgs | continue
    let (``GetElem?.getElem?, #[_, _, _, _, _, l, i]) := get.getAppFnArgs | continue
    if seen.contains e || e.hasLooseBVars then continue
    let bits ← withMainContext do return (← whnfR (← inferType e)).isAppOf ``BitVec
    if let some (m, d, i) := visitedKey? e then learn (mkAppM ``key_present #[m, d, i])
    let mut new := true
    for other in seen do
      let get := other.getArg! 1
      if get.getArg! 5 == l then
        let j := get.getArg! 6
        if let some h ← linear? (← withMainContext <| mkEq i j) then
          replaceBy do
            let f ← withLocalDeclD `i (mkConst ``Nat) fun k => mkLambdaFVars #[k] (put e i k)
            mkCongrArg f h
          new := false
          break
        learn (mkAppM (if bits then ``same_element_nat else ``same_element) #[l, d, i, j])
    if new then seen := seen.push e

/-- Whether a condition is only about numbers and lengths. -/
def plain (e : Expr) : Bool :=
  (e.find? fun
    | .const n _ => !(n matches ``And | ``Or | ``Not | ``Eq | ``Ne | ``LE.le | ``LT.lt | ``GE.ge | ``GT.gt | ``True | ``False
        | ``Int | ``Nat | ``Bool | ``List | ``Bool.true | ``Bool.false | ``HAdd.hAdd | ``HSub.hSub | ``Neg.neg | ``Nat.cast
        | ``OfNat.ofNat | ``Int.toNat | ``List.length | ``List.take | ``List.drop | ``BitVec | ``BitVec.toInt | ``BitVec.ofInt)
        && !(`inst).isPrefixOf n && !(lastName n).startsWith "inst"
    | .lam .. => true
    | _ => false).isNone
where lastName (n : Name) : String := match n with | .str _ s => s | _ => ""

/-- The element of a list that `e` reads: the list and the index. -/
def element? (e : Expr) : Option (Expr × Expr) := do
  let (``GetElem?.getElem?, #[_, _, _, _, _, l, i]) := e.getAppFnArgs | none
  return (l, i)

theorem read_back {α : Type} {l : List α} {i : Nat} (a d : α) (h : i < l.length) : ((l.set i a)[i]?).getD d = a := by
  simp [h]

/-- `e` with the value that a pass has just stored at the index in place of each
time that it reads this back, as in `xs[i] = a; xs[i] += b`. -/
partial def readBack (list place e : Expr) : Expr := e.replace fun x => do
  guard (x.isAppOfArity ``Option.getD 3)
  let (l, i) ← element? (x.getArg! 1)
  guard (l != list && i == place)
  last? l
where
  /-- The value that is there after all stores in `l`. -/
  last? (l : Expr) : Option Expr := do
    guard (l.isAppOfArity ``List.set 4 && l.getArg! 2 == place)
    guard (l.getArg! 1 == list || (last? (l.getArg! 1)).isSome)
    return readBack list place l.appArg!

/-- Use the value that a pass has just stored where it reads this back. -/
elab "read_backs" : tactic => do
  let mut seen : Array Expr := #[]
  repeat
    let some e := (← allTerms).find? fun e =>
        !e.hasLooseBVars && !seen.contains e && e.isAppOfArity ``Option.getD 3 &&
          match element? (e.getArg! 1) with
          | some (l, i) => l.isAppOfArity ``List.set 4 && l.getArg! 2 == i
          | none => false
      | break
    seen := seen.push e
    let some (l, i) := element? (e.getArg! 1) | break
    let small ← withMainContext <| mkAppM ``LT.lt #[i, ← mkAppM ``List.length #[l.getArg! 1]]
    if let some h ← linear? small then
      replaceBy (mkAppM ``read_back #[l.appArg!, e.appArg!, h])

/-- Add what `build` proves as `learn` does, or close the goal if the opposite is
known. Gives false in that case. -/
def learnOrClose (build : MetaM Expr) : TacticM Bool := do
  learn build
  withMainContext do
    let h := (← getLCtx).lastDecl.get!
    let type ← instantiateMVars h.type
    let equal (t : Expr) : Option (Expr × Expr) := t.eq?.map (·.2)
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let other ← instantiateMVars d.type
      for (no, yes, p, q) in [(h, d, type.not?, other), (d, h, other.not?, type)] do
        let some p := p | continue
        let proof ← if p == q then pure yes.toExpr else
          match equal p, equal q with
          | some (a, b), some (c, e) => if a == e && b == c then mkEqSymm yes.toExpr else continue
          | _, _ => continue
        (← getMainGoal).assign (← mkFalseElim (← getMainTarget) (mkApp no.toExpr proof))
        replaceMainGoal []
        return false
    return true

/-- Look at each value of the flags that decide what loops have seen. -/
elab "split_flags" : tactic => do
  let mut some_ := false
  for _ in [0:3] do
    let flags ← withMainContext do
      (← getLCtx).foldlM (init := #[]) fun out d => do
        if d.isImplementationDetail || !d.type.isArrow then return out
        let some b := flag? d.type.bindingDomain! | return out
        return if out.contains b then out else out.push b
    let some b := flags[0]? | break
    some_ := true
    let gs ← (← getMainGoal).cases b.fvarId!
    replaceMainGoal (gs.toList.map (·.mvarId))
    evalTactic (← `(tactic| all_goals (try simp only [Bool.true_eq_false, Bool.false_eq_true, false_implies, true_implies, eq_self, forall_const] at *)))
    -- The other flags are the same in both cases.
    if (← getGoals).isEmpty then return
  unless some_ do throwError "no flags"

/-- The conditions that `says` calls false, except for simple comparisons. -/
partial def notTrue (says proof : Expr) : MetaM (Array (Expr × Expr)) := do
  if let (``And, #[a, b]) := says.getAppFnArgs then
    return (← notTrue a (mkApp3 (mkConst ``And.left) a b proof)) ++ (← notTrue b (mkApp3 (mkConst ``And.right) a b proof))
  let table (x : Expr) := x.isApp && (x.isAppOf ``ite || x.getAppFn.isFVar)
  if let some (_, x, y) := says.eq? then
    return if y.isConstOf ``Bool.false && table x then #[(x, proof)] else #[]
  let some p := says.not? | return #[]
  let some (_, x, y) := p.eq? | return #[]
  unless y.isConstOf ``Bool.true && table x do return #[]
  return #[(x, ← mkAppM ``eq_false_of_ne_true #[proof])]

/-- Use what loops have seen for each element that is mentioned. -/
elab "each_facts" : tactic => do
  let facts : TacticM (Array LocalDecl) := withMainContext do
    return (← getLCtx).decls.toArray.reduceOption.filter fun d => !d.isImplementationDetail && d.type.getForallBody.isAppOfArity ``Each 3
  -- What a loop found is known once it is clear that it found something.
  let known ← withMainContext do return (← getLCtx).decls.toArray.reduceOption.filter (!·.isImplementationDetail)
  let mut new := false
  for d in known do
    let proof? : Option Expr ← withMainContext do
      if let (``Or, #[a, b]) := d.type.getAppFnArgs then
        if !plain a || plain b then return none
        let some no ← linear? (mkNot a) | return none
        return some (← mkAppM ``Or.resolve_left #[d.toExpr, no])
      unless d.type.isArrow && !d.type.getForallBody.isAppOfArity ``Each 3 do return none
      let (``Eq, #[.const ``Bool _, _, _]) := d.type.bindingDomain!.getAppFnArgs | return none
      let some h ← hypothesis? d.type.bindingDomain! | return none
      return some (mkApp d.toExpr (mkFVar h))
    let some proof := proof? | continue
    new := true
    unless ← learnOrClose (pure proof) do return
  if new then
    repeat
      let some d := (← getMainDecl).lctx.decls.toArray.reduceOption.find? (·.type.isAppOfArity ``And 2) | break
      let #[s] ← (← getMainGoal).cases d.fvarId | break
      replaceMainGoal [s.mvarId]
  if !new && (← facts).isEmpty then throwError "no such facts"
  evalTactic (← `(tactic| try simp only [Int.toNat_natCast, List.take_length, List.getElem?_drop] at *))
  let terms := (← allTerms).filter fun e => (element? e).isSome && !e.hasLooseBVars
  let assumed (p : Expr) : TacticM (Option Expr) := withMainContext do
    if let some h ← hypothesis? p then return some (mkFVar h)
    linear? p
  for d in ← facts do
    let mut h := d.toExpr
    let mut type := d.type
    let mut known := true
    while type.isArrow do
      let some g ← assumed type.bindingDomain! | known := false; break
      h := mkApp h g
      type := type.bindingBody!
    unless known do continue
    let (``Each, #[lo, hi, .lam _ _ body _]) := type.getAppFnArgs | continue
    let mut lists := #[]
    for e in argsFirst' body do
      if let some (l, .bvar 0) := element? e then
        unless l.hasLooseBVars || lists.contains l do lists := lists.push l
    let mut seen := #[]
    for e in terms do
      let some (l, i) := element? e | continue
      unless lists.contains l && !seen.contains i do continue
      seen := seen.push i
      let j ← withMainContext <| mkAppOptM ``Nat.cast #[mkConst ``Int, none, i]
      let some a ← assumed (← withMainContext <| mkAppM ``LE.le #[lo, j]) | continue
      let some b ← assumed (← withMainContext <| mkAppM ``LT.lt #[j, hi]) | continue
      let (proof, says) := (mkAppN h #[i, a, b], body.instantiate1 i)
      unless ← learnOrClose (mkExpectedTypeHint proof says) do return
      -- Write what an element is not as an equation, which later steps use everywhere.
      for (x, proof) in ← withMainContext (notTrue says proof) do
        learn do mkExpectedTypeHint proof (← mkEq x (mkConst ``Bool.false))

macro_rules | `(tactic| seen_facts) => `(tactic| each_facts)

theorem same_value {α β γ : Type} [BEq α] (m : List (α × β)) (f : Option β → γ) (l : List α) (d : α) (i j : Nat) :
    ¬ i = j ∨ f (m.lookup ((l[i]?).getD d)) = f (m.lookup ((l[j]?).getD d)) := by
  by_cases h : i = j
  · exact .inr (by rw [h])
  · exact .inl h

/-- Say the same for what a map has for its keys. -/
elab "value_facts" : tactic => do
  let mut seen : Array (Expr × Expr × Expr) := #[]
  for e in ← allTerms do
    unless e.isAppOfArity ``Option.getD 3 || e.isAppOfArity ``Option.isSome 2 || e.isAppOfArity ``BitVec.toNat 2 do continue
    let some look := e.find? (·.isAppOfArity ``List.lookup 5) | continue
    let some (_, d, i) := visitedKey? (look.getArg! 3) | continue
    let f := e.replace fun x => if x == look then some (.bvar 0) else none
    if e.hasLooseBVars || e == look then continue
    for (f', _, j) in seen do
      if f' == f then
        learn do
          let m := look.getArg! 4
          let keys := ((look.getArg! 3).getArg! 1).getArg! 5
          let proof ← mkAppM ``same_value #[m, .lam `x (← inferType look) f .default, keys, d, i, j]
          mkExpectedTypeHint proof (← Core.betaReduce (← inferType proof))
    seen := seen.push (f, d, i)

/-- Use that Compare puts any two times in an order, and its opposite when they
change places. It is not said that the order is transitive, because it is not when only
some of the times have a monotonic reading. The other comparisons are written with it.
Also use that the zero time is one. -/
elab "order_facts" : tactic => do
  let facts := `Vergo.Time.compare_facts
  unless (← getEnv).contains facts do throwError "no times"
  let mut found := false
  for e in ← allTerms do
    if e.hasLooseBVars then continue
    match e.getAppFnArgs with
    | (`Vergo.Time.compare, #[t, u]) =>
      found := true
      learn (return mkApp2 (mkConst facts) t u)
    | (`Vergo.Time.isZero, #[t]) =>
      if t.hasFVar then continue
      let zero := mkConst `Vergo.Time.zero_isZero
      let some (_, known, _) := (← withMainContext <| inferType zero).eq? | continue
      if ← withMainContext <| isDefEq e known then
        found := true
        learn do mkExpectedTypeHint zero (← mkEq e (mkConst ``Bool.true))
    | _ => continue
  unless found do throwError "no comparison"

/-- Use the ranges of hours, weekdays and the like. Which date a time has is not known here. -/
elab "date_facts" : tactic => do
  let clock := `Vergo.Time.clock_ranges
  let date := `Vergo.Time.date_ranges
  unless (← getEnv).contains clock do throwError "no dates"
  let parts := (← allTerms).any fun e => e.isAppOf `Vergo.Time.date || e.isAppOf `Vergo.Time.clock
  if parts then
    let rules := [`Vergo.Time.date_parts, `Vergo.Time.clock_parts].map mkCIdent
    evalTactic (← `(tactic| try simp only [$(rules[0]!):ident, $(rules[1]!):ident] at *))
  let mut found := false
  for e in ← allTerms do
    if e.hasLooseBVars then continue
    let some (fact, t) := (match e.getAppFnArgs with
      | (`Vergo.Time.hour, #[t]) | (`Vergo.Time.minute, #[t]) | (`Vergo.Time.secondOf, #[t]) | (`Vergo.Time.weekday, #[t]) => some (clock, t)
      | (`Vergo.Time.month, #[t]) | (`Vergo.Time.day, #[t]) => some (date, t)
      | _ => none)
      | continue
    let fact := mkApp (mkConst fact) t
    let type ← withMainContext <| inferType fact
    if (← withMainContext getLCtx).any (·.type == type) then continue
    learn (pure fact)
    found := true
  unless found || parts do throwError "no dates"

/-- Use what is known about Boolean values everywhere. Fails if there is nothing. -/
elab "boolean_facts" : tactic => do
  let mut seen : Array Expr := #[]
  for _ in [0:20] do
    let some h := (← withMainContext getLCtx).decls.toArray.reduceOption.find? fun d =>
        match d.type.eq? with
        | some (t, x, y) => t.isConstOf ``Bool && (y.isConstOf ``Bool.true || y.isConstOf ``Bool.false) && x.isApp && !seen.contains x
        | none => false
      | break
    let some (_, x, _) := h.type.eq? | break
    seen := seen.push x
    replaceBy (pure h.toExpr)
  if seen.isEmpty then throwError "no Boolean facts"

/-! ### Proving several goals from the same hypotheses -/

/-- Close the goal `True` or one that is a hypothesis, as it is written. The
tactics `exact` and `assumption` unfold numbers in other goals. -/
elab "known" : tactic => withMainContext do
  if (← instantiateMVars (← getMainTarget)).isConstOf ``True then
    (← getMainGoal).assign (mkConst ``True.intro)
    replaceMainGoal []
    return
  let some h ← hypothesis? (← instantiateMVars (← getMainTarget)) | throwError "not known"
  (← getMainGoal).assign (mkFVar h)
  replaceMainGoal []

/-- Close the goal if a hypothesis is false, or two of them say the opposite, as
they are written. The tactic `contradiction` also evaluates numbers. -/
elab "clash" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let type ← instantiateMVars d.type
    let no? : Option Expr ← do
      if type.isConstOf ``False then pure (some d.toExpr)
      else if let some p := type.not? then
        match p.eq? with
        | some (_, a, b) => if a == b then some <$> mkAppM' d.toExpr #[← mkEqRefl a] else (·.map fun h => mkApp d.toExpr (mkFVar h)) <$> hypothesis? p
        | none => (·.map fun h => mkApp d.toExpr (mkFVar h)) <$> hypothesis? p
      else if let some (t, a, b) := type.eq? then
        -- A Bool can be worked out, such as whether an empty map has a key.
        let value (e : Expr) : MetaM (Option ConstructorVal) := do isConstructorApp? (← if t.isConstOf ``Bool then whnf e else return e)
        match ← value a, ← value b with
        | some c, some c' => if c.name != c'.name then some <$> mkNoConfusion (mkConst ``False) d.toExpr else pure none
        | _, _ => pure none
      else pure none
    if let some no := no? then
      (← getMainGoal).assign (← mkFalseElim (← getMainTarget) no)
      replaceMainGoal []
      return
  throwError "no contradiction"

/-- Leave out steps that keep all of a list, while they are easy to see. -/
elab "whole_lists" : tactic => do
  if (← allTerms).any fun e => e.isAppOfArity ``List.take 3 || e.isAppOfArity ``List.drop 3 then
    evalTactic (← `(tactic| try simp only [Int.toNat_natCast, List.take_length, Int.reduceToNat, Int.toNat_zero, List.drop_zero] at *))

/-- Linear arithmetic as the tactic `omega` does it, but without `assumption`,
which has the same problem. -/
elab "linear" : tactic => liftMetaFinishingTactic fun g => do
  let some g ← g.falseOrByContra | return
  g.withContext do Omega.omega (← getLocalHyps).toList g

theorem empty_length {α : Type} (l : List α) : (l = []) = (l.length = 0) := propext List.length_eq_zero_iff.symm
theorem same_place {α : Type} (l : List α) {i j : Nat} (h : i = j) : l[i]? = l[j]? := by rw [h]
theorem past_end {α : Type} (l : List α) {i : Nat} (h : l.length ≤ i) : l[i]? = none := List.getElem?_eq_none h

/-- Say that a list is empty by its length, if that is what the rest is about. -/
elab "empty_lists" : tactic => do
  for _ in [0:8] do
    let terms ← allTerms
    let sized := terms.filterMap fun e => if e.isAppOfArity ``List.length 2 then some e.appArg! else none
    let some l := terms.findSome? fun e => do
        let (_, l, r) ← e.eq?
        if r.isAppOfArity ``List.nil 1 && !l.hasLooseBVars &&
          (sized.contains l || l.isAppOf ``List.take || l.isAppOf ``List.drop || l.isAppOf ``HAppend.hAppend) then some l else none
      | break
    replaceBy (mkAppM ``empty_length #[l])
    evalTactic (← `(tactic| try simp only [List.length_take, List.length_drop, List.length_append] at *))

/-- Prove that two lists made of parts of the same lists are equal, by looking at
the element at each place. -/
macro "same_lists" : tactic => `(tactic| (
  refine List.ext_getElem? fun k => ?_
  (try simp only [List.append_nil, List.nil_append, List.append_assoc, List.getElem?_append, List.getElem?_take, List.getElem?_drop,
    List.length_append, List.length_take, List.length_drop, List.length_nil, List.getElem?_nil])
  (repeat' split_if) <;> first
  | (exfalso; linear)
  | exact same_place _ (by linear)
  | (rw [past_end _ (by linear)]; try rw [past_end _ (by linear)])))

/-- Whether this says that two lists are equal. -/
def listsEqual (e : Expr) : Bool := match e.eq? with
  | some (t, _, b) => t.isAppOfArity ``List 1 && !b.isAppOf ``List.nil
  | none => false

/-- How many keys the table `e` compares `x` with, if it is one. -/
partial def tableKeys (e x : Expr) : Option Nat := do
  if e.isConstOf ``Bool.true || e.isConstOf ``Bool.false then return 0
  let (``ite, #[_, c, _, a, b]) := e.getAppFnArgs | none
  let (_, y, k) ← c.eq?
  guard (y == x && !k.hasFVar && !k.hasLooseBVars && (a.isConstOf ``Bool.true || a.isConstOf ``Bool.false))
  return (← tableKeys b x) + 1

/-- Read `e` as a table of constants that says yes or no, such as a set of stop
words, and what the table is asked: `if x = "a" then true else if x = "b" then …`. -/
def table? (e : Expr) : Option (Expr × Expr) := do
  if e.isApp && e.appFn!.isLambda then
    let _ ← tableKeys e.appFn!.bindingBody! (.bvar 0)
    guard !e.appFn!.hasFVar
    return (e.appFn!, e.appArg!)
  let (``ite, #[_, c, _, _, _]) := e.getAppFnArgs | none
  let (α, x, _) ← c.eq?
  guard ((← tableKeys e x) > 1)
  let f := Expr.lam `key α (e.replace fun t => if t == x then some (.bvar 0) else none) .default
  guard !(f.hasFVar || f.hasLooseBVars)
  return (f, x)

/-- Forget what a table of constants has where a loop has seen what it says about
each element of a list. Then nothing splits it into one case for each key. A
table that is asked about a constant stays as it is. -/
elab "hide_tables" : tactic => do
  let locals (g : MVarId) : MetaM (Array LocalDecl) := do
    return (← g.getDecl).lctx.decls.toArray.reduceOption.filter (!·.isImplementationDetail)
  let mut (seen, asked) : Array Expr × Array Expr := (#[], #[])
  let mut opened := #[]
  for d in ← locals (← getMainGoal) do
    let type ← instantiateMVars d.type
    let each := (type.find? (·.isAppOf ``Each)).isSome
    let calls ← IO.mkRef (#[] : Array (Expr × Expr))
    type.forEach' fun e => do
      let some call := table? e | return true
      calls.modify (·.push call)
      return false
    let calls ← calls.get
    if calls.isEmpty then continue
    opened := opened.push (d.fvarId, type)
    for (f, x) in calls do
      if !x.hasFVar && !x.hasLooseBVars then asked := asked.push f
      else if each && !seen.contains f then seen := seen.push f
  let tables := seen.filter (!asked.contains ·)
  if tables.isEmpty then throwError "no tables"
  let mut g ← getMainGoal
  for (h, type) in opened do
    let call := type.replace fun e => do
      let (f, x) ← table? e
      if tables.contains f then some (.app f x) else none
    if call != type then g ← g.replaceLocalDeclDefEq h call
  for f in tables do
    let hyps := (← locals g).map (·.fvarId)
    let (_, _, g') ← g.withContext do g.generalizeHyp #[{ expr := f, xName? := some `table }] hyps
    g := g'
  replaceMainGoal [g]
  evalTactic (← `(tactic| try simp only [Bool.not_eq_true] at *))

theorem joined_element {α : Type} (l : List α) (y d : α) (i : Nat) :
    ((l ++ [y])[i]?).getD d = if i < l.length then (l[i]?).getD d else if i = l.length then y else d := by
  rw [List.getElem?_append]
  split
  · rfl
  · split
    · rename_i h; rw [h, Nat.sub_self]; rfl
    · rw [List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)]; rfl

/-- Tell the last element of a list from the others where something is known about
each of the others, as after a loop that appends to a list when the code appends
one more. -/
elab "joined_elements" : tactic => do
  let known ← withMainContext do
    return (← getLCtx).decls.toArray.reduceOption.filterMap fun d =>
      if !d.isImplementationDetail && (d.type.find? (·.isAppOf ``Each)).isSome then some d.type else none
  if known.isEmpty then throwError "no such facts"
  let mut found := false
  for _ in [0:4] do
    let some (l, y, d, i) := (← allTerms).findSome? fun e => do
        if e.hasLooseBVars || !e.isAppOfArity ``Option.getD 3 then none
        let (list, i) ← element? (e.getArg! 1)
        let (``HAppend.hAppend, #[_, _, _, _, l, ys]) := list.getAppFnArgs | none
        let (_, [y]) ← ys.listLit? | none
        if known.any fun t => (t.find? (· == l)).isSome then some (l, y, e.appArg!, i) else none
      | break
    found := true
    replaceBy (mkAppM ``joined_element #[l, y, d, i])
  unless found do throwError "no such elements"

/-- Carries a goal through tactics that rewrite the hypotheses. -/
def Goal (_ : Nat) (_ : Prop) : Prop := True

theorem true_decide (p : Prop) [Decidable p] : (true = decide p) = p := by by_cases h : p <;> simp [h]
theorem false_decide (p : Prop) [Decidable p] : (false = decide p) = ¬p := by by_cases h : p <;> simp [h]

theorem fold_trim_known (t s x : List (BitVec 8)) (b : Bool) (h : s = x) (e : RuleFold.folds t (RuleTrim.trim x) = b) (y : List (BitVec 8)) :
    ¬ y = s ∨ RuleFold.folds t (RuleTrim.trim y) = b := by
  by_cases same : y = s
  · exact .inr (by rw [same, h, e])
  · exact .inl same

/-- Add what strings.EqualFold gives for the result of strings.TrimSpace, if the
string is one that is known to be some constant. -/
elab "fold_trim_facts" : tactic => do
  let mut results := #[]
  for e in ← allTerms do
    if e.isAppOfArity ``RuleFold.folds 2 && e.appArg!.isAppOfArity ``RuleTrim.trim 1 && !e.hasLooseBVars && !results.contains e then results := results.push e
  if results.isEmpty then throwError "no result"
  for d in (← withMainContext getLCtx).decls.toArray.reduceOption do
    if d.isImplementationDetail then continue
    let some (_, a, b) := (← instantiateMVars d.type).eq? | continue
    for (x, value, h) in [(a, b, pure d.toExpr), (b, a, mkEqSymm d.toExpr)] do
      let some cs ← bytes? value | continue
      if (← bytes? x).isSome then continue
      for e in results do
        let t := e.getArg! 0
        let some small ← bytes? t | continue
        let result := toExpr (RuleFold.folds small (RuleTrim.trim cs))
        learn do
          let left := mkApp2 (mkConst ``RuleFold.folds) t (mkApp (mkConst ``RuleTrim.trim) value)
          let known ← mkExpectedTypeHint (← mkEqRefl result) (← mkEq left result)
          return mkAppN (mkConst ``fold_trim_known) #[t, x, value, result, ← h, known, e.appArg!.appArg!]

/-! ### Sets of bytes

strings.TrimLeft looks up a byte in a table or a word of bits, which says little
about a byte that a rule compares with letters. Such a function is not opened.
Lean tries it on all 256 bytes once, and then the proofs know the ranges of bytes
that it accepts. -/

theorem byte_set (f g : BitVec 8 → Bool)
    (h : ((List.range 256).all fun n => f (BitVec.ofNat 8 n) == g (BitVec.ofNat 8 n)) = true) (c : BitVec 8) : f c = g c := by
  have h := List.all_eq_true.mp h c.toNat (List.mem_range.mpr c.isLt)
  simpa using h

/-- Whether a function of one byte works with a table or bits. -/
def coded (n : Name) : MetaM Bool := do
  let .str _ "implementation" := n | return false
  let some (.defnInfo d) := (← getEnv).find? n | return false
  let .forallE _ byte (.const ``Bool _) _ := d.type | return false
  unless byte == mkApp (mkConst ``BitVec) (mkNatLit 8) || byte == mkApp (mkConst ``BitVec) (toExpr 8) do return false
  return (d.value.find? fun
    | .const (.str _ s) _ => s.startsWith "byteTable" || s == "hShiftLeft"
    | _ => false).isSome

/-- The ranges of bytes that `f` accepts: the first, and the one after the last. -/
def ranges? (f : Expr) : MetaM (Option (Array (Nat × Nat))) := do
  let mut out := #[]
  for n in [0:256] do
    let value ← ofExceptKernelException (Kernel.whnf (← getEnv) {} (mkApp f (← mkAppM ``BitVec.ofNat #[toExpr 8, toExpr n])))
    if value.isConstOf ``Bool.true then
      match out.back? with
      | some (lo, hi) => if hi == n then out := out.pop.push (lo, n + 1) else out := out.push (n, n + 1)
      | none => out := out.push (n, n + 1)
    else unless value.isConstOf ``Bool.false do return none
  return some out

/-- The known sets: for each hypothesis that `learn_sets` added, the function. -/
def knownSets : MetaM (Array (Name × FVarId)) := do
  (← getLCtx).foldlM (init := #[]) fun out d => do
    unless d.userName == `byte_set do return out
    let .forallE _ _ body _ := d.type | return out
    let some (_, e, _) := body.eq? | return out
    return out.push (e.getAppFn.constName, d.fvarId)

/-- Add what each such function in the rule accepts, if that is a few ranges. -/
elab "learn_sets" : tactic => do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := (← instantiateMVars (← getMainTarget)).getUsedConstants
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n || !n.components.any fun c => c == `Callee0 || c == `implementation || c.toString.startsWith "Callee" then continue
    seen := seen.insert n
    let some (.defnInfo d) := env.find? n | continue
    todo := todo ++ d.value.getUsedConstants
    unless ← coded n do continue
    let f := mkConst n
    let some ranges ← ranges? f | continue
    if ranges.size > 8 then continue
    let byte := mkApp (mkConst ``BitVec) (toExpr 8)
    let g ← withLocalDeclD `c byte fun c => do
      let x ← mkAppM ``BitVec.toNat #[c]
      let parts ← ranges.mapM fun (lo, hi) => do
        return mkAnd (← mkAppM ``LE.le #[toExpr lo, x]) (← mkAppM ``LT.lt #[x, toExpr hi])
      let some last := parts.back? | mkLambdaFVars #[c] (mkConst ``Bool.false)
      mkLambdaFVars #[c] (← mkDecide (parts.pop.foldr mkOr last))
    let type ← withLocalDeclD `c byte fun c => do mkForallFVars #[c] (← mkEq (mkApp f c) (g.beta #[c]))
    let proof ← mkExpectedTypeHint (mkApp3 (mkConst ``byte_set) f g (← mkEqRefl (mkConst ``Bool.true))) type
    let (_, g) ← (← (← getMainGoal).assert `byte_set type proof).intro1P
    replaceMainGoal [g]

/-- Say which ranges a byte is in, in place of asking such a function. -/
elab "byte_sets" : tactic => do
  for (n, h) in ← withMainContext knownSets do
    let mut done := #[]
    for e in ← allTerms do
      if e.isAppOfArity n 1 && !e.hasLooseBVars && !done.contains e then
        done := done.push e
        replaceBy (return mkApp (mkFVar h) e.appArg!)
    replaceMainGoal [← (← getMainGoal).tryClear h]

/-- Add the facts about whole numbers that what loops have seen brought in. -/
elab "wrapped_facts" : tactic => do
  unless (← allTerms).any fun e => e.isAppOfArity ``BitVec.toInt 2 && !e.hasLooseBVars do throwError "no such numbers"
  evalTactic (← `(tactic| ((try element_ranges); add_facts)))

theorem value_size {κ α : Type} [BEq κ] [LawfulBEq κ] {m : List (κ × List α)} {P : κ × List α → Prop} (h : ∀ x, x ∈ m → P x) (k : κ) :
    ((m.lookup k).getD []).length = 0 ∨ P (k, (m.lookup k).getD []) := by
  match e : m.lookup k with
  | none => exact .inl rfl
  | some v => exact .inr (h _ (lookup_mem e))

theorem item_size {α : Type} {l : List (List α)} {P : List α → Prop} (h : ∀ x, x ∈ l → P x) (i : Nat) :
    ((l[i]?).getD []).length = 0 ∨ P ((l[i]?).getD []) := by
  match e : l[i]? with
  | none => exact .inl rfl
  | some v => exact .inr (h _ (List.mem_of_getElem? e))

/-- Add what is known about each text that is read from a map or a list, so that a
function can be called with it. -/
elab "value_sizes" : tactic => do
  let mut found := false
  let reads := (← allTerms).filter fun e => match e.getAppFnArgs with
    | (``Option.getD, #[_, look, none_]) => (look.isAppOfArity ``List.lookup 5 || look.isAppOfArity ``GetElem?.getElem? 7) && none_.isAppOf ``List.nil && !e.hasLooseBVars
    | _ => false
  for d in (← withMainContext getLCtx).decls.toArray.reduceOption do
    if d.isImplementationDetail || !d.type.isForall then continue
    for e in reads do
      let (look, before) := (e.getArg! 1, ← getMainGoal)
      try
        learn do
          let fact ← if look.isAppOf ``List.lookup then mkAppM ``value_size #[d.toExpr, look.getArg! 3] else mkAppM ``item_size #[d.toExpr, look.appArg!]
          mkExpectedTypeHint fact (← Core.betaReduce (← instantiateMVars (← inferType fact)))
        withMainContext do unless (← getLCtx).lastDecl.any fun f => (f.type.find? (· == e)).isSome do throwError "another map"
        found := true
      catch _ => setGoals (before :: (← getGoals).drop 1)
  unless found do throwError "no value"
  evalTactic (← `(tactic| try simp only [] at *))

/-- The numbers whose texts occur in the goal or in what is known. Each comes with
the namespace of `decimal`, which is in the model or in DecimalText.lean. -/
def numberTexts : TacticM (Array (Name × Expr)) := do
  let mut out := #[]
  for e in ← allTerms do
    let .app (.const (.str ns "decimal") _) n := e | continue
    if !n.hasLooseBVars && !out.contains (ns, n) then out := out.push (ns, n)
  return out

/-- Add that a number has at least one digit, and that different numbers have
different texts. -/
elab "number_facts" : tactic => do
  let all ← numberTexts
  if all.isEmpty then throwError "no number"
  for h : i in [0:all.size] do
    let (ns, n) := all[i]
    learn (mkAppM (ns ++ `decimal_length) #[n])
    for (_, m) in all[:i].toArray do learn (mkAppM (ns ++ `decimal_inj) #[m, n])

/-- Prove a goal about texts that contain numbers. -/
elab "number_rule" : tactic => do
  let some (ns, _) := (← numberTexts)[0]? | throwError "no number"
  let same := mkIdent (ns ++ `decimal_inj)
  evalTactic (← `(tactic| (
    apply Classical.byContradiction
    intro wrong
    (try simp only [$same:ident, List.append_cancel_left_eq, List.append_cancel_right_eq, List.append_eq, List.cons_append, List.nil_append,
      List.cons.injEq, List.length_append, List.length_cons, List.length_nil, List.take_left, Int.toNat_natCast, true_and,
      ne_eq, Classical.not_not, decide_eq_false_iff_not, decide_eq_true_eq] at *)
    (try number_facts)
    first
      | omega
      | (simp_all; done)
      | (simp_all; omega)
      | grind)))

theorem index_place (c : BitVec 8) (s : List (BitVec 8)) :
    (RuleSplit.index s c = -1 ∧ Each 0 s.length (fun j => (s[j]?).getD 0 ≠ c)) ∨
      (0 ≤ RuleSplit.index s c ∧ RuleSplit.index s c < s.length ∧ (s[(RuleSplit.index s c).toNat]?).getD 0 = c ∧
        Each 0 (RuleSplit.index s c) (fun j => (s[j]?).getD 0 ≠ c)) := by
  by_cases h : c ∈ s
  · have ⟨e, n⟩ := RuleSplit.cut c s h
    have i := RuleSplit.index_append c _ (RuleSplit.after c s) n
    generalize RuleSplit.before c s = a at *
    generalize RuleSplit.after c s = b at *
    subst e
    rw [i]
    refine .inr ⟨by omega, by simp; omega, by simp, fun j _ k e => n ?_⟩
    rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega), Option.getD_some] at e
    exact e ▸ List.getElem_mem _
  · refine .inl ⟨RuleSplit.index_none c s h, fun j _ k e => h ?_⟩
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at e
    exact e ▸ List.getElem_mem _

/-- Say what a search for one byte found when loops have looked at the same bytes. -/
elab "search_places" : tactic => do
  let seen ← withMainContext do
    return (← getLCtx).any fun d => !d.isImplementationDetail && (d.type.find? (·.isConstOf ``Each)).isSome
  unless seen do throwError "no such facts"
  evalTactic (← `(tactic| try simp only [RuleSplit.index_self, Int.toNat_natCast, List.take_length] at *))
  let mut done := #[]
  for e in ← allTerms do
    if e.isAppOfArity ``RuleSplit.index 2 && !e.hasLooseBVars && !done.contains e then done := done.push e
  if done.isEmpty then throwError "no search"
  for e in done do
    let (s, c) ← withMainContext do return (← Term.exprToSyntax (e.getArg! 0), ← Term.exprToSyntax (e.getArg! 1))
    evalTactic (← `(tactic| all_goals rcases index_place $c $s with ⟨_, _⟩ | ⟨_, _, _, _⟩))

/-- How large a value that starts at 1 is after `i` passes that multiply it by `c`. -/
def grown (c : Nat) (i : Int) : Int := ((c ^ i.toNat : Nat) : Int)

theorem grown_least {c : Nat} (i : Int) (h : 0 < c) : 1 ≤ grown c i := by
  have : 0 < c ^ i.toNat := Nat.pow_pos h
  unfold grown; omega

theorem grown_start {c : Nat} {i : Int} (h : i ≤ 0) : grown c i = 1 := by
  rw [grown, show i.toNat = 0 by omega]; rfl

theorem grown_next {c : Nat} {i j : Int} (h : 0 ≤ i) (e : j = i + 1) : grown c j = c * grown c i := by
  rw [grown, grown, show j.toNat = i.toNat + 1 by omega, Nat.pow_succ, Nat.mul_comm]; simp

theorem grown_most {c n : Nat} {i m : Int} (h : 0 < c) (e : i ≤ (n : Int)) (k : ((c ^ n : Nat) : Int) = m) : grown c i ≤ m := by
  subst k
  have : c ^ i.toNat ≤ c ^ n := Nat.pow_le_pow_right h (by omega)
  unfold grown; omega

/-- Say how long the results are of the calls that a pass makes, as `callSizes` does. -/
def resultSizesOfCalls : TacticM Unit := do
  let hyps ← withMainContext do
    return (← getLCtx).decls.toArray.reduceOption.filter fun d => !d.isImplementationDetail && d.userName.eraseMacroScopes == `vergo_sizes
  for d in hyps do
    for e in ← allTerms do
      if e.isApp && !e.hasLooseBVars && (d.type.find? (· == e.appFn!)).isSome && e.appFn!.isFVar then
        learn do
          let proof := mkApp d.toExpr e.appArg!
          mkExpectedTypeHint proof (← openPairs (← inferType proof))
where openPairs (e : Expr) : MetaM Expr := Meta.transform e (post := fun e => do
  match e with
  | .proj ``Prod i x => match x.getAppFnArgs with
    | (``Prod.mk, #[_, _, a, b]) => return .done (if i == 0 then a else b)
    | _ => return .done e
  | _ => match e.getAppFnArgs with
    | (``Prod.fst, #[_, _, x]) => return .done (if x.isAppOfArity ``Prod.mk 4 then x.getArg! 2 else e)
    | (``Prod.snd, #[_, _, x]) => return .done (if x.isAppOfArity ``Prod.mk 4 then x.getArg! 3 else e)
    | _ => return .continue)

/-- Say how long the results of calls are, how `grown` changes in a pass and how
large it can be. -/
elab "pass_facts" : tactic => do
  resultSizesOfCalls
  let mut seen : Array (Expr × Expr) := #[]
  for e in ← allTerms do
    let (``grown, #[c, i]) := e.getAppFnArgs | continue
    if !e.hasLooseBVars && !seen.contains (c, i) then seen := seen.push (c, i)
  let int (n : Nat) : Expr := toExpr (n : Int)
  for (c, i) in seen do
    let some base := c.nat? | continue
    let positive ← withMainContext do mkDecideProof (← mkAppM ``LT.lt #[toExpr 0, c])
    learn (mkAppM ``grown_least #[i, positive])
    if let some h ← linear? (← withMainContext do mkAppM ``LE.le #[i, int 0]) then
      learn (mkAppOptM ``grown_start #[c, i, h])
    -- The least number of passes that is certain to be enough.
    let enough (n : Nat) : TacticM (Option Expr) := do linear? (← withMainContext do mkAppM ``LE.le #[i, ← mkAppOptM ``Nat.cast #[mkConst ``Int, none, toExpr n]])
    if let some h ← enough 64 then
      let mut lo := 0
      let mut hi := 64
      let mut proof := h
      while lo < hi do
        let mid := (lo + hi) / 2
        match ← enough mid with
        | some h =>
          hi := mid
          proof := h
        | none => lo := mid + 1
      let most := int (base ^ hi)
      learn do
        let same ← mkDecideProof (← mkEq (← mkAppOptM ``Nat.cast #[mkConst ``Int, none, ← mkAppM ``HPow.hPow #[c, toExpr hi]]) most)
        mkAppM ``grown_most #[positive, proof, same]
    for (c', j) in seen do
      if c' == c && j != i then
        let some first ← linear? (← withMainContext do mkAppM ``LE.le #[int 0, i]) | continue
        let some next ← linear? (← withMainContext do mkEq j (← mkAppM ``HAdd.hAdd #[i, int 1])) | continue
        learn (mkAppOptM ``grown_next #[c, i, j, first, next])

/-- Use the value of each variable of type Bool that is known. -/
elab "known_flags" : tactic => do
  let mut found := false
  repeat
    let value? ← withMainContext do
      (← getLCtx).findDeclM? fun d => do
        if d.isImplementationDetail then return none
        let type ← instantiateMVars d.type
        let (no, e) := match type.not? with | some e => (true, e) | none => (false, type)
        let some b := flag? e | return none
        return some (d.fvarId, b.fvarId!, e.appArg!.isConstOf ``Bool.true != no)
    let some (h, b, value) := value? | break
    found := true
    let g ← getMainGoal
    let gs ← g.cases b
    let mut left := []
    for s in gs do
      -- One of the two cases is impossible.
      let h := (s.subst.apply (.fvar h))
      let same := s.ctorName == if value then ``Bool.true else ``Bool.false
      if same then
        left := (← s.mvarId.tryClear h.fvarId!) :: left
      else s.mvarId.withContext do
        let type ← instantiateMVars (← inferType h)
        let no ← if type.isAppOf ``Not then pure (mkApp h (← mkEqRefl type.appArg!.appArg!)) else mkNoConfusion (mkConst ``False) h
        s.mvarId.assign (← mkFalseElim (← s.mvarId.getType) no)
    replaceMainGoal left
  unless found do throwError "no flags"

/-- Say that a part of a list is empty by its length. -/
elab "empty_parts" : tactic => do
  unless (← allTerms).any (·.isAppOf ``RuleSplit.pieces) do throwError "no parts"
  evalTactic (← `(tactic| simp only [RuleSplit.part_empty] at *))

macro "loop_facts" : tactic => `(tactic| (
  forget_runs
  flag_facts
  (try sort_start)
  (try subst_vars)
  (try hide_tables) <;>
  byte_sets <;>
  (try search_places) <;>
  (try rune_facts) <;>
  whole_lists <;>
  (repeat' split_if) <;>
  (try simp only [bitvec_to_nat, BitVec.le_def, BitVec.lt_def, BitVec.toNat_eq,
    BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_not,
    BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat, gt_iff_lt, ge_iff_le, ne_eq, Classical.not_not, Nat.reduceMod,
    BitVec.toNat_ofInt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Int.shiftRight_eq_div_pow,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate, List.length_take, List.length_drop, List.length_set,
    Bool.true_eq_false, Bool.false_eq_true, forall_const, false_implies, not_true_eq_false, not_false_eq_true,
    decide_eq_decide, true_decide, false_decide, eq_self, true_implies, implies_true, Prod.mk.injEq, decide_true, decide_false,
    false_iff, true_iff, iff_true, iff_false, true_and, and_true, false_and, and_false, true_or, or_true, false_or, or_false,
    Nat.reducePow, Int.reducePow, Nat.reduceSub, Nat.reduceAdd] at *) <;>
  (try (joined_elements <;> (repeat' split_if))) <;>
  (try (known_flags <;> (try simp only [Bool.true_eq_false, Bool.false_eq_true, forall_const, false_implies, true_implies,
    implies_true, not_true_eq_false, not_false_eq_true, eq_self, true_and, and_true, false_and, and_false, true_or, or_true, false_or, or_false] at *))) <;>
  (try clash) <;>
  (try (exfalso; linear)) <;>
  (try read_backs) <;>
  (try element_ranges) <;>
  (try add_facts) <;>
  (try part_facts) <;>
  (try empty_parts) <;>
  (try each_facts) <;>
  (try wrapped_facts) <;>
  (try pass_facts) <;>
  (try empty_lists) <;>
  (try same_elements) <;>
  (try number_facts) <;>
  (try library_facts) <;>
  (try order_facts) <;>
  (try date_facts) <;>
  (try sort_facts) <;>
  (try trim_facts) <;>
  (try fold_facts) <;>
  (try fold_trim_facts) <;>
  (try value_facts) <;>
  (try (boolean_facts <;>
    (try simp only [Bool.true_eq_false, Bool.false_eq_true, forall_const, false_implies, not_true_eq_false,
      not_false_eq_true, true_implies, implies_true, decide_true, decide_false, eq_self, false_iff, true_iff,
      iff_true, iff_false] at *) <;>
    (try clash)))))

/-- Whether this is about a result that a library knows. -/
def usesLibrary (e : Expr) : Bool := (e.find? fun x => x.isConst && RuleText.fromLibrary x.constName!).isSome

/-- Prove that two texts are equal if one of them is a result that a library knows. -/
elab "library_part" : tactic => do
  let goal ← instantiateMVars (← getMainTarget)
  unless listsEqual goal && usesLibrary goal do throwError "no result"
  evalTactic (← `(tactic| library_rule))

/-- Whether this is about a search for a byte in a text that is put together. -/
def searchesJoined (e : Expr) : Bool :=
  (e.find? fun x => x.isAppOfArity ``RuleSplit.index 2 && (x.getArg! 0).isAppOf ``HAppend.hAppend).isSome

/-- Prove that a search finds a byte in a text that has it in one of its parts. -/
elab "found_part" : tactic => do
  unless searchesJoined (← instantiateMVars (← getMainTarget)) do throwError "no search in a joined text"
  evalTactic (← `(tactic| (
    simp only [RuleSplit.index_self, RuleSplit.index_found, RuleSplit.index_missing, RuleSplit.index_is_missing, ge_iff_le, ne_eq, Classical.not_not,
      List.mem_append, List.mem_cons, true_or, or_true]
    done)))


/-- Allow twice as much recursion as Lean does at the start. The search for loops is
deep already, and each step of `loop_facts` makes it deeper. -/
def deeper (prove : TacticM α) : TacticM α :=
  withTheReader Core.Context (fun c => { c with maxRecDepth := c.currRecDepth + 2 * defaultMaxRecDepth }) prove

/-- Run a search that may fail or take longer than `thousands` of heartbeats, or
than what is left of the limit around it. -/
def limited (thousands : Nat) (search : TacticM α) (otherwise : α) : TacticM α := do
  let saved ← Tactic.saveState
  let around ← readThe Core.Context
  let left := (around.maxHeartbeats + around.initHeartbeats - (← IO.getNumHeartbeats)) / 1000
  let thousands := if around.maxHeartbeats == 0 then thousands else max 1 (min thousands left)
  tryCatchRuntimeEx
    (withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := thousands * 1000 })
      (Term.withoutErrToSorry (deeper search)))
    (fun _ => do saved.restore; return otherwise)

/-- Run a tactic as `limited` does. Failing or taking too long is an ordinary
failure, so that the next attempt can start. -/
elab "within " thousands:num " => " t:tacticSeq : tactic => do
  unless ← limited thousands.getNat (do evalTactic t; return true) false do throwError "attempt failed"

-- What a library tries has a limit of its own, because `first` cannot go on after
-- it if it recurses too deeply.
macro "loop_close" : tactic => `(tactic| first | known | linear | (same_lists; done) | found_part | within 20000 => library_part | grind)

def closes (goal : Expr) (tactic : Syntax) (thousands : Nat) : TacticM Bool :=
  limited thousands (otherwise := false) do
    let m ← mkFreshExprSyntheticOpaqueMVar goal
    return (← Tactic.run m.mvarId! (Tactic.withoutRecover (evalTactic tactic))).isEmpty

/-- The answers of `follow` so far. Paths through a pass start with the same
conditions, so the same questions come up again. A proof does not depend on these
answers: it is checked in full later. -/
initialize answers : IO.Ref (Std.HashMap (Expr × Array FVarId) (Array Bool)) ← IO.mkRef {}

/-- Read `p` as `x + k ≤ y`, where `x` or `y` is missing next to a constant. If
one with the same `x` and `y` is false, so are those with a larger `k`. -/
def gap? (p : Expr) : Option ((Option Expr × Option Expr) × Int) := do
  let (a, b, k) ← match p.getAppFnArgs with
    | (``LE.le, #[_, _, a, b]) => some (a, b, 0)
    | (``LT.lt, #[_, _, a, b]) => some (a, b, 1)
    | _ => none
  let part (e : Expr) : Option Expr × Int := match number? e, e.getAppFnArgs with
    | some c, _ => (none, c)
    | none, (``HAdd.hAdd, #[_, _, _, _, x, c]) => match number? c with
      | some c => (some x, c)
      | none => (some e, 0)
    | none, _ => (some e, 0)
  let ((x, c), (y, d)) := (part a, part b)
  return ((x, y), k + c - d)

/-- Leave out each fact that says less than another one with the same `x` and `y`. -/
def strongest (facts : Array Expr) : Array Expr := Id.run do
  let gaps := facts.map gap?
  return (facts.zipIdx.filter fun (_, i) => match gaps[i]! with
    | some (sides, k) => !gaps.zipIdx.any fun (g, j) => g.any fun (sides', k') => sides' == sides && (k < k' || k == k' && j < i)
    | none => true).map (·.1)

/-- Which of `goals` follow from `hyps` for all values of `vars`. With `hard`,
goals outside linear arithmetic get a second, slower attempt. -/
def follow (hard : Bool) (vars hyps goals : Array Expr) : TacticM (Array Bool) := do
  if goals.all (·.isConstOf ``True) then return goals.map fun _ => true
  let tags := (goals.mapIdx fun i g => mkApp2 (mkConst ``Goal) (toExpr i) g).filter (!·.appArg!.isConstOf ``True)
  let all ← mkForallFVars vars (← (hyps ++ tags).foldrM (mkArrow · ·) (mkConst ``False))
  -- What else is known can help, too.
  let known := (← getLCtx).decls.toArray.reduceOption.filter (!·.isImplementationDetail) |>.map (·.fvarId)
  let question := (mkApp (toExpr hard) all, known)
  if let some answer := (← answers.get)[question]? then return answer
  let start ← Tactic.saveState
  let result ← limited 400000 (otherwise := goals.map fun _ => false) do
    let mut ok := goals.map fun _ => true
    let gaps := goals.map gap?
    let m ← mkFreshExprSyntheticOpaqueMVar all
    for g in ← Tactic.run m.mvarId! (evalTactic (← `(tactic| (intros; loop_facts)))) do
      let mut g := g
      let mut left := #[]
      for d in (← g.getDecl).lctx do
        if let (``Goal, #[i, p]) := (← instantiateMVars d.type).getAppFnArgs then
          let some i := i.nat? | throwError "no goal number"
          left := left.push (i, p)
          g ← g.tryClear d.fvarId
      -- Those that say the least come first, because a false one can settle others.
      for (i, p) in left.qsort fun (i, _) (j, _) => (gaps[i]!.map (·.2)).getD 0 < (gaps[j]!.map (·.2)).getD 0 do
        if let some (sides, k) := gaps[i]! then
          if (gaps.zip ok).any fun (g, good) => !good && g.any fun (sides', k') => sides' == sides && k' ≤ k then
            ok := ok.set! i false
        if ok[i]! then
          let good ← g.withContext do
            if ← closes p (← `(tactic| (intros; first | known | linear))) 20000 then return true
            if listsEqual p then if ← closes p (← `(tactic| same_lists)) 20000 then return true
            if searchesJoined p then if ← closes p (← `(tactic| found_part)) 20000 then return true
            if listsEqual p && usesLibrary p then if ← closes p (← `(tactic| library_rule)) 20000 then return true
            if hard then closes p (← `(tactic| grind)) 20000 else return false
          ok := ok.set! i good
    return ok
  start.restore
  -- An answer near the end of a limit can be no only because of that.
  let around ← readThe Core.Context
  if around.maxHeartbeats == 0 || (← IO.getNumHeartbeats) + 400000000 < around.maxHeartbeats + around.initHeartbeats then
    answers.modify (·.insert question result)
  return result

/-! ### Reading the loop -/

/-- One way through a pass: the conditions that lead there and the outcome. In
between uses, each is a function of the loop variables. -/
structure Path where
  conds : Array Expr
  outcome : Expr
  deriving Inhabited

def Path.at (p : Path) (states : Array Expr) : Path :=
  ⟨p.conds.map (·.beta states), p.outcome.beta states⟩

def isOutcome (e : Expr) (name : String) : Bool :=
  match e.getAppFn with
  | .const (.str _ s) _ => s == name
  | _ => false

def outcomes (ps : Array Path) (name : String) : Array Path := ps.filter (isOutcome ·.outcome name)

/-- What it means that a returned Bool is true. -/
def meaning (b : Expr) : MetaM Expr := do
  if b.isAppOfArity ``decide 2 then return b.getArg! 0
  if b.isConstOf ``Bool.true then return mkConst ``True
  if b.isConstOf ``Bool.false then return mkConst ``False
  mkEq b (mkConst ``Bool.true)

/-- Leave out the paths that cannot happen and the conditions that always hold. -/
def feasible (states : Array Expr) (ps : Array Path) (relevant : Expr → Bool := fun _ => true) :
    TacticM (Array Path) := do
  let mut out := #[]
  for p in ps do
    let mut conds := #[]
    let mut possible := true
    for c in p.conds do
      if relevant c then
        let r ← follow false states conds #[c, mkNot c]
        if r[1]! then possible := false; break
        if r[0]! then continue
      conds := conds.push c
    if possible then out := out.push ⟨conds, p.outcome⟩
  return out

/-- A loop that starts with the loop variables `init`. What a pass does is a
function of these variables. -/
structure Loop where
  /-- What the loop is given: the inputs of its function and the first values. -/
  inputs : Array Expr
  init : Array Expr
  step : Expr

instance : Inhabited Loop := ⟨⟨#[], #[], default⟩⟩

def Loop.withStates [Inhabited α] (l : Loop) (use : Array Expr → TacticM α) : TacticM α := do
  let decls ← l.init.mapIdxM fun i e => do return (Name.mkSimple s!"s{i}", ← inferType e)
  withLocalDeclsDND decls use

/-- The loop variables after a pass that goes on. -/
def Loop.after (l : Loop) (p : Path) : Array Expr :=
  let args := p.outcome.getAppArgs
  args[args.size - l.init.size:].toArray

/-! ### Reading the generated definitions -/

def lastName (n : Name) : String := match n with | .str _ s => s | _ => ""

/-- Whether `n` is the model of a function with a loop, which has a `run` beside it. -/
def loops (n : Name) : MetaM Bool := do
  return lastName n == "implementation" && (← getEnv).contains (n.getPrefix ++ `run)

/-- Whether this compares or negates floating-point numbers. The definitions
turn that into statements about their bits as numbers. -/
def floats (n : Name) : Bool :=
  [`Vergo.Float, `Vergo.Float32, `Vergo.Float64].contains n.getPrefix && ["isNaN", "lt", "le", "eq", "neg", "rank", "min", "max"].contains (lastName n)

/-- Whether this is a search in a string. -/
def searches (n : Name) : Bool := n == `Vergo.indexByte || n == `Vergo.countByte

/-- The theorem in the proof that says what a function returns. It is there for
functions that write a number as text and for those that a library knows. -/
def result (n : Name) : Name := n.getPrefix ++ `written
def knowsResult (n : Name) : MetaM Bool := do
  return lastName n == "implementation" && (← getEnv).contains (result n)

/-- Whether to replace a definition by what it stands for. -/
def opens (n : Name) : MetaM Bool := do
  let s := lastName n
  if n == `Vergo.Time.before || n == `Vergo.Time.after || n == `Vergo.Time.equal then return true
  if n == `Vergo.Time.inZone || n == `Vergo.Time.makeDate || n == `Vergo.Time.addDate then return true
  if s == "implementation" then return !(← loops n) && !(← knowsResult n) && !(← knownSets).any (·.1 == n)
  return s == "entry" || s == "step" || s == "indexLimit" || s.startsWith "block"

/-- A call result that is matched on: these definitions are a `match`. -/
def matches_ (n : Name) : Bool :=
  let s := lastName n
  n == `Vergo.Run.bind || n == `Vergo.Outcome.bind || n == `Vergo.Outcome.bindOr || s.startsWith "ran"

/-- What stands for a function without loops whose results a library knows, such as
those of math/bits. Its code would only be in the way. -/
def counted? (n : Name) : MetaM (Option Expr) := do
  unless lastName n == "implementation" do return none
  let some info := (← getEnv).find? (n.getPrefix ++ `counted) | return none
  return info.type.eq?.map (·.2.2)

/-- Replace all such definitions, also those that depend on a call's result. -/
partial def openAll (e : Expr) (which : Name → MetaM Bool := opens) : MetaM Expr := do
  RuleSort.useNames <| ← Meta.transform e (pre := fun e => do
    let .const n _ := e.getAppFn | return .continue
    if searches n && e.getAppNumArgs == 2 then
      let (s, c) := (e.getArg! 0, e.getArg! 1)
      if n == `Vergo.indexByte then return .visit (mkApp2 (mkConst ``RuleSplit.index) s c)
      return .visit (← mkAppOptM ``Nat.cast #[mkConst ``Int, none, ← mkAppM ``List.count #[c, s]])
    if let some known ← counted? n then return .visit (mkAppN known e.getAppArgs).headBeta
    unless floats n || (← which n) do return .continue
    match ← delta? e with
    | some e => return .visit e.headBeta
    | none => return .continue)

def isCtor (e : Expr) : MetaM Bool := do
  let .const n _ := e.getAppFn | return false
  return (← getEnv).isConstructor n

/-- Whether the search only tries what is true for any results of the functions
with loops. It is an option because the search runs tactics, which keep options. -/
def anyResults : MetaM Bool := return (← getOptions).getBool `vergo.any_results

/-- The namespaces of the models that are in the namespace `ns`, with those in them. -/
partial def calleesIn (env : Environment) (ns : Name) : Array Name := Id.run do
  let mut out := #[]
  for i in [0:100] do
    let callee := ns ++ Name.mkSimple s!"Callee{i}"
    unless env.contains (callee ++ `implementation) do break
    out := out.push callee ++ calleesIn env callee
  return out

/-- Whether the model in the namespace `ns` has a loop and calls functions with loops. -/
def severalLoops (env : Environment) (ns : Name) : Bool :=
  env.contains (ns ++ `run) && (calleesIn env ns).any fun c => env.contains (c ++ `run)

/-- Whether the search opens no call of `n`, and goes on with any results of it. In
the second attempt these are only the functions with a loop that call others with loops,
such as strconv.Atoi. The rest of a rule often needs nothing from them, but does need
what a short loop found. -/
def anyResultsOf (n : Name) : MetaM Bool := do
  unless ← loops n do return false
  if ← anyResults then return true
  return (← getOptions).getBool `vergo.any_long_results && severalLoops (← getEnv) n.getPrefix

/-- Whether this is the type of a Go struct. -/
def isRecord (t : Expr) : MetaM Bool := do
  let .const n _ := t | return false
  return n.getPrefix == `GoRecords && isStructure (← getEnv) n

/-- A field of a struct, or what the struct has there if `e` says so. -/
def fieldOf (n f : Name) (e : Expr) : MetaM Expr := do
  let info := getStructureCtor (← getEnv) n
  if e.isAppOfArity info.name info.numFields then
    if let some i := (getStructureFields (← getEnv) n).idxOf? f then return e.getArg! i
  return mkApp (mkConst (n ++ f)) e

/-- The fields of a struct, also of structs in it. Of another value, only itself. -/
partial def leaves (e : Expr) : MetaM (Array Expr) := do
  let t ← whnfR (← inferType e)
  unless ← isRecord t do return #[e]
  let n := t.constName!
  (getStructureFields (← getEnv) n).foldlM (init := #[]) fun out f => do return out ++ (← leaves (← fieldOf n f e))

/-- Write the fields of a known struct directly. -/
def openFields (e : Expr) : MetaM Expr := do
  let env ← getEnv
  Meta.transform e (post := fun e => do
    let .app (.const n _) x := e | return .done e
    let some info := env.getProjectionFnInfo? n | return .done e
    if n.getPrefix.getPrefix == `GoRecords && x.isAppOf info.ctorName then return .done x.getAppArgs[info.i]!
    return .done e)

/-- Write the fields of a known tuple directly. -/
def openTuples (e : Expr) : MetaM Expr := Meta.transform e (post := fun e => do
  match e.getAppFnArgs with
  | (``Prod.fst, #[_, _, p]) => if p.isAppOfArity ``Prod.mk 4 then return .done (p.getArg! 2)
  | (``Prod.snd, #[_, _, p]) => if p.isAppOfArity ``Prod.mk 4 then return .done (p.getArg! 3)
  | _ => pure ()
  return .done e)

/-- Write the parts of known tuples and structs directly. -/
partial def openParts (e : Expr) : MetaM Expr := do
  let e' ← openFields (← openTuples e)
  if e' == e then return e else openParts e'

/-- The arguments of an outcome, with the fields of a struct in its place. -/
def outcomeArgs (outcome : Expr) : MetaM (Array Expr) := do outcome.getAppArgs.flatMapM fun x => do leaves (← openParts x)

/-- Evaluate as far as the result of an `if` or a loop is not needed. The
second result is the part that has to be known to go on. -/
partial def reduce (e : Expr) : MetaM (Expr × Option Expr) := do
  let e := e.consumeMData.headBeta
  if e.isAppOfArity ``ite 5 then return (e, some e)
  let .const n _ := e.getAppFn | return (e, none)
  if ← isCtor e then
    -- A pass that can leave a struct in several ways is several paths.
    if lastName n == "next" || lastName n == "done" then
      for x in e.getAppArgs do
        if x.isAppOfArity ``ite 5 then if ← isRecord (← whnfR (← inferType x)) then return (e, some x)
    return (e, none)
  if ← knowsResult n <||> anyResultsOf n then return (e, some e)
  if (← opens n) || matches_ n || lastName n == "implementation" then
    if let some e' ← delta? e then return ← reduce (← openAll e' fun _ => return false)
  if lastName n == "run" || lastName n == "runRec" then return (e, some e)
  if let some m ← matchMatcherApp? e then
    if m.discrs.size == 1 then
      let (d, stuck) ← reduce m.discrs[0]!
      let e := { m with discrs := #[d] }.toExpr
      if stuck.isSome then return (e, stuck)
      match ← reduceMatcher? e with
      | .reduced e => return ← reduce e
      | _ => return (e, none)
  return (e, none)

theorem of_ite {α : Type} (p : α → Prop) {c : Prop} [Decidable c] {a b : α}
    (yes : c → p a) (no : ¬ c → p b) : p (if c then a else b) := by
  by_cases h : c
  · rw [if_pos h]; exact yes h
  · rw [if_neg h]; exact no h

theorem of_true {α : Type} (p : α → Prop) {c : Prop} [Decidable c] {a b : α} (h : c) (yes : p a) : p (if c then a else b) := by
  rwa [if_pos h]
theorem of_false {α : Type} (p : α → Prop) {c : Prop} [Decidable c] {a b : α} (h : ¬ c) (no : p b) : p (if c then a else b) := by
  rwa [if_neg h]
theorem of_any {α : Type} (p : α → Prop) {c : Prop} [Decidable c] {a b : α} (yes : p a) (no : p b) : p (if c then a else b) := by
  split
  · exact yes
  · exact no

/-- An outcome with the fields of structs in their place. Only `Path` holds it, and
it has no type. -/
def flat (outcome : Expr) : MetaM Expr := do
  if isOutcome outcome "next" || isOutcome outcome "done" then return mkAppN outcome.getAppFn (← outcomeArgs outcome)
  return outcome

/-- Every way through one pass. -/
partial def allPaths (e : Expr) (conds : Array Expr := #[]) : MetaM (Array Path) := do
  let (e, stuck) ← reduce e
  match stuck with
  | some s =>
    let (``ite, #[_, c, _, a, b]) := s.getAppFnArgs | return #[⟨conds, e⟩]
    return (← allPaths (put e s a) (conds.push c)) ++ (← allPaths (put e s b) (conds.push (mkNot c)))
  | none => return #[⟨← conds.mapM openParts, ← flat e⟩]

/-- Prove `goal e` by following every path through `e`. -/
partial def onPaths (goal : Expr → MetaM Expr) (leaf : Expr → TacticM Expr) (e : Expr) : TacticM Expr := do
  let (e, stuck) ← reduce e
  let some s := stuck | leaf e
  let (``ite, #[α, c, dec, a, b]) := s.getAppFnArgs | leaf e
  let motive ← withLocalDeclD `z α fun z => do mkLambdaFVars #[z] (← goal (put e s z))
  let yes ← withLocalDeclD `h c fun h => do mkLambdaFVars #[h] (← onPaths goal leaf (put e s a))
  let no ← withLocalDeclD `h (mkNot c) fun h => do mkLambdaFVars #[h] (← onPaths goal leaf (put e s b))
  return mkAppN (mkConst ``of_ite) #[α, motive, c, dec, a, b, yes, no]

/-- Prove `goal` with a tactic or fail. -/
def proveBy (goal : Expr) (t : TacticM Syntax) : TacticM Expr := do
  let m ← mkFreshExprSyntheticOpaqueMVar goal
  let rest ← deeper <| Tactic.run m.mvarId! (Tactic.withoutRecover do evalTactic (← t))
  unless rest.isEmpty do throwError "open goals for {goal}"
  instantiateMVars m

/-- What proves a fact where a library knows more than linear arithmetic can use. -/
syntax "library_close" : tactic
macro_rules | `(tactic| library_close) => `(tactic| fail "no library")

/-- Prove a fact that the search already found to be true. -/
def settleFact (goal : Expr) : TacticM Expr := proveBy goal
  `(tactic| (intros; forget_runs; first
    | (exfalso; linear)
    | library_close
    | (loop_facts <;> (repeat' apply And.intro) <;> (try intros) <;> loop_close)))

/-- Forget everything that is not about numbers and lengths. -/
elab "keep_plain" : tactic => do
  let mut g ← getMainGoal
  for d in (← g.getDecl).lctx.decls.toArray.reverse.reduceOption do
    if d.isImplementationDetail then continue
    let type ← instantiateMVars d.type
    if (← g.withContext (isProp type)) && !plain type then g ← g.tryClear d.fvarId
  replaceMainGoal [g]

/-- Prove a fact as `settleFact` does, but only from what is plain. -/
def settlePlain (goal : Expr) : TacticM Expr := proveBy goal
  `(tactic| (intros; forget_runs; keep_plain; first
    | (exfalso; linear)
    | (loop_facts <;> (repeat' apply And.intro) <;> (try intros) <;> loop_close)))

/-- The proofs of plain facts in the context. -/
def getPlain : MetaM (Array Expr) := do
  (← getLCtx).foldlM (init := #[]) fun out d => do
    if !d.isImplementationDetail && d.userName == `plain then return out.push d.toExpr else return out

/-- Prove a plain statement by linear arithmetic from the plain facts in the context. -/
def fromPlain? (goal : Expr) : MetaM (Option Expr) := do
  let saved ← saveState
  try
    let m ← mkFreshExprSyntheticOpaqueMVar goal
    let some g ← m.mvarId!.falseOrByContra | return some (← instantiateMVars m)
    g.withContext do
      let own := (← getLCtx).lastDecl.get!.toExpr
      let facts ← getPlain
      Omega.omega (if facts.contains own then facts else facts.push own).toList g
    return some (← instantiateMVars m)
  catch _ =>
    saved.restore
    return none

/-- `e` without what makes a plain statement hard for linear arithmetic, and a proof that they are equal. -/
def tidyPlain (e : Expr) : TacticM (Expr × Expr) := do
  let thms ← [``List.length_take, ``List.length_drop, ``Int.toNat_natCast, ``List.take_length, ``Int.ofNat_eq_coe,
    ``true_and, ``and_true, ``false_and, ``and_false, ``not_true_eq_false, ``not_false_eq_true, ``Nat.sub_zero].foldlM (init := ({} : SimpTheorems)) (·.addConst ·)
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simp e ctx (simprocs := #[← Simp.getSimprocs])
  return (r.expr, ← r.getProof)

/-- The proof that `use` makes from a plain fact `c`. -/
def withPlain (c : Expr) (use : TacticM Expr) : TacticM Expr := withLocalDeclD `h c fun h => do
  let (c', same) ← tidyPlain c
  let rest ← withLocalDeclD `plain c' fun h' => do mkLambdaFVars #[h'] (← use)
  mkLambdaFVars #[h] (mkApp rest (← mkEqMP same h))

/-- Prove `goal e` as `onPaths` does, but only with the plain conditions. A path
that these rule out is left out. -/
partial def onPlainPaths (goal : Expr → MetaM Expr) (e : Expr) (leaf : Expr → Unit → TacticM Expr) : TacticM Expr := do
  let (e, stuck) ← reduce e
  let some s := stuck | leaf e ()
  let (``ite, #[α, c, dec, a, b]) := s.getAppFnArgs | leaf e ()
  let motive ← withLocalDeclD `z α fun z => do mkLambdaFVars #[z] (← goal (put e s z))
  let args := #[α, motive, c, dec, a, b]
  let (yes, no) := (put e s a, put e s b)
  unless plain c do
    return mkAppN (mkConst ``of_any) (args ++ #[← onPlainPaths goal yes leaf, ← onPlainPaths goal no leaf])
  let (c', same) ← tidyPlain c
  let some' (p : Expr) : TacticM (Option Expr) := do if p.isConstOf ``True then return some (mkConst ``True.intro) else fromPlain? p
  if let some h ← some' c' then
    return mkAppN (mkConst ``of_true) (args ++ #[← mkEqMPR same h, ← onPlainPaths goal yes leaf])
  if let some h ← some' (mkNot c') then
    return mkAppN (mkConst ``of_false) (args ++ #[← mkEqMPR (← mkCongrArg (mkConst ``Not) same) h, ← onPlainPaths goal no leaf])
  return mkAppN (mkConst ``of_ite) (args ++ #[← withPlain c (onPlainPaths goal yes leaf), ← withPlain (mkNot c) (onPlainPaths goal no leaf)])

/-- Run `prove` without the loop variables `vars`. A tactic may use everything
that it sees, also in a proof of something that they have no part in. -/
def outside (vars : Array Expr) (prove : TacticM α) : TacticM α := do
  let lctx := vars.foldl (fun l v => l.erase v.fvarId!) (← getLCtx)
  withLCtx lctx (← getLocalInstances) prove

/-- A loop that stores elements in a list has made `l` from `first`: the length
is the same, `Q` is true for the elements from `lo` up to `hi`, and the others
are as they were. -/
def Wrote {α : Type} (lo hi : Int) (first l : List α) (d : α) (Q : Nat → α → Prop) : Prop :=
  (0 ≤ lo ∧ lo ≤ hi) ∧ l.length = first.length ∧ ∀ j : Nat,
    (lo ≤ (j : Int) → (j : Int) < hi → Q j ((l[j]?).getD d)) ∧ (¬ (lo ≤ (j : Int) ∧ (j : Int) < hi) → l[j]? = first[j]?)

theorem Wrote.start {α : Type} {lo i : Int} (l : List α) (d : α) (Q : Nat → α → Prop) (h : 0 ≤ lo) (e : i = lo) : Wrote lo i l l d Q :=
  ⟨by omega, rfl, fun _ => ⟨fun _ _ => by omega, fun _ => rfl⟩⟩

theorem Wrote.next {α : Type} {lo i i' : Int} {first l l' : List α} {d : α} {Q : Nat → α → Prop} (h : Wrote lo i first l d Q)
    (size : l'.length = l.length) (rest : ∀ j, j ≠ i.toNat → l'[j]? = l[j]?) (e : i' = i + 1)
    (q : l[i.toNat]? = first[i.toNat]? → Q i.toNat ((l'[i.toNat]?).getD d)) : Wrote lo i' first l' d Q := by
  obtain ⟨o, len, h⟩ := h
  refine ⟨by omega, size.trans len, fun j => ⟨fun a b => ?_, fun out => ?_⟩⟩
  · by_cases c : j = i.toNat
    · subst c; exact q ((h _).2 (by omega))
    · rw [rest j c]; exact (h j).1 a (by omega)
  · rw [rest j (by omega)]; exact (h j).2 (by omega)

theorem Wrote.set {α : Type} {lo i i' : Int} {first l : List α} {d x : α} {Q : Nat → α → Prop} (h : Wrote lo i first l d Q)
    (e : i' = i + 1) (n : i < (l.length : Int)) (q : l[i.toNat]? = first[i.toNat]? → Q i.toNat x) :
    Wrote lo i' first (l.set i.toNat x) d Q :=
  h.next (by simp) (fun j c => by rw [List.getElem?_set_ne (Ne.symm c)]) e fun s => by
    have := h.1
    rw [List.getElem?_set_self (by omega)]; exact q s

theorem Wrote.keep {α : Type} {lo i i' : Int} {first l : List α} {d : α} {Q : Nat → α → Prop} (h : Wrote lo i first l d Q)
    (e : i' = i + 1) (q : l[i.toNat]? = first[i.toNat]? → Q i.toNat ((l[i.toNat]?).getD d)) : Wrote lo i' first l d Q :=
  h.next rfl (fun _ _ => rfl) e q

/-- What this says about the parts of the list, up to an end `hi`. -/
theorem Wrote.all {α : Type} {lo i : Int} {first l : List α} {d : α} {Q : Nat → α → Prop} (h : Wrote lo i first l d Q)
    (hi : Int) (a : hi ≤ i) (b : i ≤ hi ∨ (l.length : Int) ≤ hi) : l.length = first.length ∧
      Each lo hi (fun j => Q j ((l[j]?).getD d)) ∧ Each hi first.length (fun j => (l[j]?).getD d = (first[j]?).getD d) := by
  obtain ⟨_, len, h⟩ := h
  exact ⟨len, fun j x y => (h j).1 x (by omega), fun j x y => congrArg (·.getD d) ((h j).2 (by omega))⟩

theorem Wrote.parts {α : Type} {lo i : Int} {first l : List α} {d : α} {Q : Nat → α → Prop} (h : Wrote lo i first l d Q)
    (hi : Int) (a : hi ≤ i) (b : i ≤ hi ∨ (l.length : Int) ≤ hi) :
    Each 0 lo (fun j => (l[j]?).getD d = (first[j]?).getD d) ∧ l.length = first.length ∧
      Each lo hi (fun j => Q j ((l[j]?).getD d)) ∧ Each hi first.length (fun j => (l[j]?).getD d = (first[j]?).getD d) :=
  ⟨fun j x y => congrArg (·.getD d) ((h.2.2 j).2 (by omega)), h.all hi a b⟩

/-- A loop that appends elements has made `l` from a list with `lo` elements, and
`Q` is true for each new one and its place. -/
def Grew {α : Type} (lo : Nat) (l : List α) (d : α) (Q : Nat → α → Prop) : Prop :=
  lo ≤ l.length ∧ Each lo l.length (fun j => Q j ((l[j]?).getD d))

theorem Grew.start {α : Type} (l : List α) (d : α) (Q : Nat → α → Prop) : Grew l.length l d Q :=
  ⟨Nat.le_refl _, fun _ _ _ => by omega⟩

theorem Grew.next {α : Type} {lo : Nat} {l : List α} {d x : α} {Q : Nat → α → Prop} (h : Grew lo l d Q) (q : Q l.length x) :
    Grew lo (l ++ [x]) d Q := by
  refine ⟨by have := h.1; simp; omega, fun j a b => ?_⟩
  by_cases c : j < l.length
  · simp only [List.getElem?_append_left c]; exact h.2 j a (by omega)
  · have : j = l.length := by simp at b; omega
    subst this; simpa using q

theorem Grew.push {α : Type} {lo : Nat} {l ys : List α} {d x : α} {Q : Nat → α → Prop} (h : Grew lo (l ++ ys) d Q)
    (q : Q (l.length + ys.length) x) : Grew lo (l ++ (ys ++ [x])) d Q := by
  rw [← List.append_assoc]; exact h.next (by rwa [List.length_append])

/-! ### Guessing -/

/-- The value of a read outside a slice, as the models write it. -/
partial def zero? (t : Expr) : TermElabM (Option Expr) := do
  let t ← whnfR t
  if ← isRecord t then
    let info := getStructureCtor (← getEnv) t.constName!
    let mut args := #[]
    for t in ← ctorTypes info.name do
      let some z ← zero? t | return none
      args := args.push z
    return some (mkAppN (mkConst info.name) args)
  let stx ← match t.getAppFn.constName? with
    | some ``Int | some ``BitVec => `(0)
    | some ``Bool => `(false)
    | some ``List => `([])
    | _ => return none
  return some (← instantiateMVars (← Term.elabTermEnsuringType stx t))
where
  ctorTypes (c : Name) : MetaM (Array Expr) := do
    forallTelescope (← inferType (mkConst c)) fun ys _ => ys.mapM (inferType ·)

def isNumber (e : Expr) : MetaM Bool := do
  let t ← whnfR (← inferType e)
  return t.isConstOf ``Int || t.isAppOf ``BitVec

def asInt (e : Expr) : MetaM Expr := do
  let t ← whnfR (← inferType e)
  if t.isAppOf ``BitVec then toInteger (← mkAppM ``BitVec.toNat #[e]) else toInteger e

/-- A number, or the length of a list. -/
def size? (x : Expr) : MetaM (Option Expr) := do
  if ← isNumber x then return some x
  if (← whnfR (← inferType x)).isAppOf ``List then
    if let (``List.replicate, #[_, n, _]) := x.getAppFnArgs then
      -- The size of a new list is most often the length of another one.
      if let (``Int.toNat, #[m]) := n.getAppFnArgs then if m.isAppOf ``Nat.cast then return some m
      return some (← toInteger n)
    return some (← toInteger (← mkAppM ``List.length #[x]))
  return none

/-- The numbers among the inputs and the lengths of the lists, also in structs. -/
def sizes (inputs : Array Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  for x in inputs do
    for x in ← leaves x do
      if let some s ← size? x then unless out.contains s do out := out.push s
  return out

def lengthOf (l : Expr) : MetaM Expr := do toInteger (← mkAppM ``List.length #[l])

/-- The greatest length that the inputs of a rule can have, if it is known. -/
def lengthLimit? : MetaM (Option Expr) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let (``LE.le, #[_, _, n, most]) := (← instantiateMVars d.type).getAppFnArgs | continue
    let (``Nat.cast, #[_, _, size]) := n.getAppFnArgs | continue
    if size.isAppOf ``List.length && most.int?.isSome then return some most
  return none

/-- `e` without comparisons of a character with a constant. That constant says
nothing about the numbers that a loop counts. -/
def withoutRunes (e : Expr) : Expr := e.replace fun e => do
  guard (e.getAppNumArgs ≥ 2)
  let (a, b) := (e.appFn!.appArg!, e.appArg!)
  guard ((a.isAppOf `Vergo.runeAt && (number? b).isSome) || (b.isAppOf `Vergo.runeAt && (number? a).isSome))
  return mkConst ``True

/-- Facts that may hold before every pass, whatever the rule says. -/
def comparisons (l : Loop) (states : Array Expr) (ps : Array Path) : MetaM (Array Expr) := do
  let next := ps.filter (isOutcome ·.outcome "next")
  let mut out := #[]
  let mut moving := #[]
  for i in [0:states.size] do
    -- Most loops keep something, such as the length of a slice they range over.
    if next.all fun p => (l.after p)[i]! == states[i]! then
      out := out.push (← mkEq states[i]! l.init[i]!)
      continue
    let (now, first) := (← leaves states[i]!, ← leaves l.init[i]!)
    let after ← next.mapM fun p => leaves (l.after p)[i]!
    for k in [0:now.size] do
      if after.all fun xs => xs[k]! == now[k]! then
        out := out.push (← mkEq now[k]! first[k]!)
      else if let some s ← size? now[k]! then
        moving := moving.push (s, (← size? first[k]!).getD first[k]!)
      else if first[k]!.isConstOf ``Bool.true || first[k]!.isConstOf ``Bool.false then
        -- A flag can say which of two loops this is.
        out := out.push (← mkEq now[k]! first[k]!)
  let mut others ← sizes l.inputs
  -- A loop over a part of a list keeps the length of that part next to it.
  let most? ← lengthLimit?
  let same (i : Nat) := next.all fun p => (l.after p)[i]! == states[i]!
  for i in [0:states.size] do
    let list := l.init[i]!
    if list.isFVar || !same i || !(← whnfR (← inferType list)).isAppOf ``List then continue
    let size ← lengthOf list
    for j in [0:states.size] do
      unless same j && l.init[j]! == size do continue
      out := out.push (← mkEq states[j]! (← lengthOf states[i]!))
      others := others.push states[j]!
      if let some most := most? then out := out.push (← mkAppM ``LE.le #[states[j]!, most])
  for e in l.init ++ (ps.map fun p => p.conds.push p.outcome).flatten do
    for c in argsFirst (withoutRunes e) #[] do
      if (number? c).isSome && !others.contains c then others := others.push c
  for h : i in [0:moving.size] do
    let (s, start) := moving[i]
    let type ← inferType s
    let mut against := others
    for x in #[start] ++ (moving[i+1:].toArray.map (·.1)) do
      unless against.contains x do against := against.push x
    for x in against do
      unless ← isDefEq (← inferType x) type do continue
      out := (out.push (← mkAppM ``LE.le #[s, x])).push (← mkAppM ``LE.le #[x, s])
      if (number? x).isSome then continue
      out := (out.push (← mkAppM ``LT.lt #[s, x])).push (← mkAppM ``LT.lt #[x, s])
      if type.isConstOf ``Int then
        for (a, b) in [(s, x), (x, s)] do
          out := out.push (← mkAppM ``LE.le #[a, ← mkAppM ``HAdd.hAdd #[b, toExpr (1 : Int)]])
    for (t, start') in moving[i+1:] do
      let sum ← mkAppM ``HAdd.hAdd #[← asInt s, ← asInt t]
      let first ← mkAppM ``HAdd.hAdd #[← asInt start, ← asInt start']
      out := (out.push (← mkAppM ``LE.le #[sum, first])).push (← mkAppM ``LE.le #[first, sum])
  return out

partial def conjuncts (e : Expr) : Array Expr :=
  match e.getAppFnArgs with
  | (``And, #[a, b]) => conjuncts a ++ conjuncts b
  | _ => #[e]

/-- Natural numbers that may get smaller on every pass. -/
def measures (l : Loop) (states : Array Expr) : MetaM (Array Expr) := do
  let ends ← (← sizes l.inputs).mapM asInt
  let vars ← (← states.filterM isNumber).mapM asInt
  let mut out := #[]
  for s in vars do
    for t in ends ++ vars do
      unless t == s do out := out.push (← mkAppM ``Int.toNat #[← mkAppM ``HSub.hSub #[t, s]])
    out := out.push (← mkAppM ``Int.toNat #[s])
    -- A loop that counts down to the first element ends at -1.
    out := out.push (← mkAppM ``Int.toNat #[← mkAppM ``HAdd.hAdd #[s, toExpr (1 : Int)]])
  -- A loop can take elements off a list until it is empty.
  for s in states do
    if (← whnfR (← inferType s)).isAppOf ``List then out := out.push (← mkAppM ``List.length #[s])
  return out

/-- Measures for a loop that turns a flag on or off in a pass of its own. -/
def flagMeasures (l : Loop) (states : Array Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  for m in ← measures l states do
    for s in states do
      unless (← inferType s).isConstOf ``Bool do continue
      for (yes, no) in [(1, 0), (0, 1)] do
        let flag ← mkAppM ``ite #[← mkEq s (mkConst ``Bool.true), toExpr (yes : Nat), toExpr (no : Nat)]
        out := out.push (← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[toExpr 2, m], flag])
  return out

/-- Measures for a loop that counts up to a constant. -/
def constantMeasures (ps : Array Path) (_ : Loop) (states : Array Expr) : MetaM (Array Expr) := do
  let mut ends := #[]
  for c in ps.flatMap (·.conds) do
    for e in argsFirst c #[] do
      if (number? e).isSome && !ends.contains e then ends := ends.push e
  let mut out := #[]
  for s in ← states.filterM isNumber do
    for e in ends do
      if ← isDefEq (← inferType e) (← inferType s) then
        out := out.push (← mkAppM ``Int.toNat #[← mkAppM ``HSub.hSub #[← asInt e, ← asInt s]])
  return out

/-! ### Searching -/

def keep (xs : Array Expr) (ok : Array Bool) : Array Expr :=
  (xs.zip ok).filterMap fun (x, b) => if b then some x else none

/-- The guesses that each of `passes` keeps, given facts `known` to hold before every
pass. A pass is its conditions and the outcome, which has the next loop variables. -/
def keptBy (hard : Bool) (states known guesses : Array Expr) (passes : Array Path) : TacticM (Array Expr) := do
  let mut left := guesses
  -- Those with the most cases in their values take longest, so they come last.
  let cases (p : Path) : Nat := ((argsFirst p.outcome #[]).filter (·.isAppOf ``ite)).size
  let passes := (passes.map fun p => (cases p, p)).insertionSort (fun a b => a.1 < b.1) |>.map (·.2)
  repeat
    let before := left
    for p in passes do
      let after := p.outcome.getAppArgs[p.outcome.getAppNumArgs - states.size:].toArray
      -- One guess can fall after the other, such as limits for a number that grows.
      repeat
        let now := left
        -- Most passes leave most numbers alone.
        let goals := now.map fun g => let g' := g.replaceFVars states after; if g' == g then mkConst ``True else g'
        left := keep now (← follow hard states (known ++ strongest now ++ p.conds) goals)
        if left.size == now.size then break
    if left.size == before.size then break
  return left

/-- The guesses that hold at the start and that every pass keeps, given facts
`known` to hold before every pass. -/
def inductive_ (l : Loop) (hard : Bool) (states : Array Expr) (ps : Array Path) (known guesses : Array Expr) :
    TacticM (Array Expr) := do
  let left := keep guesses (← follow hard #[] #[] (guesses.map (·.replaceFVars states l.init)))
  keptBy hard states known left (outcomes ps "next")

/-- Leave out facts that linear arithmetic gets from the others. -/
def prune (facts : Array Expr) : TacticM (Array Expr) := do
  let facts := strongest facts
  let mut out := facts
  for f in facts.reverse do
    let rest := out.filter (· != f)
    if ← closes (← rest.foldrM (mkArrow · ·) f) (← `(tactic| (intros; omega))) 5000 then out := rest
  return out

def decreasing? (l : Loop) (hard : Bool) (states : Array Expr) (ps : Array Path) (facts : Array Expr)
    (measures : Loop → Array Expr → MetaM (Array Expr) := measures) : TacticM (Option Expr) := do
  let ms ← measures l states
  let mut ok := ms.map fun _ => true
  for p in ps do
    if isOutcome p.outcome "next" then
      unless ok.any id do return none
      let goals ← (ms.zip ok).mapM fun (m, good) => if good then mkAppM ``LT.lt #[m.replaceFVars states (l.after p), m] else return mkConst ``True
      ok := ok.zipWith (· && ·) (← follow hard states (facts ++ p.conds) goals)
  return (keep ms ok)[0]?

/-- Why a loop ends without a panic, as functions of the loop variables. -/
structure Search where
  paths : Array Path
  facts : Array Expr
  measure : Expr
  /-- Whether this follows from only the plain conditions. -/
  plain : Bool := false
  deriving Inhabited

/-! ### Loops as relations -/

/-- A call that a pass makes, as a function of the arguments that depend on the
pass. For all of them, `ends` proves that it returns `result`, which is made of
what `fn` gives. -/
structure Called where
  call : Expr
  fn : Expr
  result : Expr
  /-- The proof for each input. It can need that an int holds the length of the input. -/
  ends : Expr
  deriving Inhabited

/-- One run of a loop that ends with `results`. -/
structure Ran where
  loop : Loop
  search : Search
  S : Expr
  R : Expr
  /-- The passes `M`, the facts `C` that hold before each of them, and the proof
  that they get to `results`. -/
  M : Expr
  C : Expr
  proof : Expr
  /-- The facts in `C` that `withBack` added to those in `search`. -/
  fromEnd : Array Expr := #[]
  /-- The calls in a pass, and the facts in `C` that follow from their results. -/
  calls : Array Called := #[]
  fromCalls : Array Expr := #[]
  /-- The facts in `C` about what the passes stored in lists. -/
  stored : Array Expr := #[]
  /-- The facts in `C` about all keys of maps and all elements of lists. -/
  mapped : Array Expr := #[]
  /-- Whether `stored` says something about a text that the loop does not return. -/
  built : Bool := false
  /-- What was tried for `fromCalls` without a proof. -/
  unproved : Array Expr := #[]
  view : Expr
  results : Array Expr
  /-- What the model of the run returns, and a proof that it does. -/
  value : Expr
  ends : Expr
  /-- For a function that a library knows, a proof that it accepts its input. -/
  accepts : Option Expr := none
  deriving Inhabited

def product (ts : Array Expr) : MetaM Expr := do
  if ts.isEmpty then return mkConst ``Unit
  ts.pop.foldrM (fun a b => mkAppM ``Prod #[a, b]) ts.back!

def tuple (xs : Array Expr) : MetaM Expr := do
  if xs.isEmpty then return mkConst ``Unit.unit
  xs.pop.foldrM (fun a b => mkAppM ``Prod.mk #[a, b]) xs.back!

def fields (n : Nat) (x : Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  let mut x := x
  for _ in [1:n] do
    out := out.push (← mkAppM ``Prod.fst #[x])
    x ← mkAppM ``Prod.snd #[x]
  return if n == 0 then #[] else out.push x

/-- `fun x : S => f x.1 x.2 …` -/
def onTuple (S : Expr) (n : Nat) (f : Expr) : MetaM Expr :=
  withLocalDeclD `x S fun x => do mkLambdaFVars #[x] (f.beta (← fields n x))

/-- Read a pass, as the generated `Step` type gives it, as an `Out`. -/
def viewOf (step S R : Expr) : MetaM Expr := withLocalDeclD `x step fun x => do
  let .const n _ := step.getAppFn | throwError "no step type"
  let info ← getConstInfoInduct n
  let out := mkApp2 (mkConst ``Out) S R
  let mut alts := #[]
  for c in info.ctors do
    alts := alts.push <| ← forallTelescope (← inferType (mkConst c)) fun ys _ => do
      mkLambdaFVars ys (← match lastName c with
        | "next" => do pure (mkApp3 (mkConst ``Out.next) S R (← tuple (← ys.flatMapM leaves)))
        | "done" => do pure (mkApp3 (mkConst ``Out.done) S R (← tuple (← ys.flatMapM leaves)))
        | _ => pure (mkApp2 (mkConst ``Out.bad) S R))
  let motive ← withLocalDeclD `x step fun x => mkLambdaFVars #[x] out
  mkLambdaFVars #[x] (mkAppN (mkConst (n ++ `casesOn) [1]) (#[motive, x] ++ alts))

def ctorTypes (c : Name) : MetaM (Array Expr) := do
  forallTelescope (← inferType (mkConst c)) fun ys _ => ys.mapM (inferType ·)

/-- The types of the `leaves` of values with these types. -/
partial def leafTypes (types : Array Expr) : MetaM (Array Expr) := types.flatMapM fun t => do
  let t' ← whnfR t
  if ← isRecord t' then leafTypes (← ctorTypes (getStructureCtor (← getEnv) t'.constName!).name) else return #[t]

/-- The values with these types that have the `leaves` xs. -/
partial def fromLeaves (types xs : Array Expr) : MetaM (Array Expr) := return (← go types xs.toList).1
where
  go (types : Array Expr) (xs : List Expr) : MetaM (Array Expr × List Expr) :=
    types.foldlM (init := (#[], xs)) fun (out, xs) t => do
      let t ← whnfR t
      if ← isRecord t then
        let info := getStructureCtor (← getEnv) t.constName!
        let (args, xs) ← go (← ctorTypes info.name) xs
        return (out.push (mkAppN (mkConst info.name) args), xs)
      let x :: xs := xs | throwError "too few values"
      return (out.push x, xs)

/-- All the facts at once. -/
def conj (facts : Array Expr) : Expr := facts.pop.foldr mkAnd (facts.back?.getD (mkConst ``True))

/-- `body`, a statement about the loop variables `vars`, as one about a tuple. -/
def forStates (S : Expr) (vars : Array Expr) (body : Expr) : MetaM Expr := do
  withLocalDeclD `x S fun x => do
    let fs ← fields vars.size x
    mkLambdaFVars #[x] ((← mkLambdaFVars vars body).beta fs)

/-- The proof that `use` makes from a proof of `I`. -/
def withFacts (I : Expr) (use : Expr → TacticM Expr) : TacticM Expr :=
  withLocalDeclD `known I fun h => do mkLambdaFVars #[h] (← use h)

/-- Leave out the paths for flags with other values than the `facts` say. -/
def withFlags (states facts : Array Expr) (ps : Array Path) : Array Path :=
  let flags := facts.filterMap fun e => do
    let (_, s, b) ← e.eq?
    if states.contains s && (b.isConstOf ``Bool.true || b.isConstOf ``Bool.false) then some (s, b.isConstOf ``Bool.true) else none
  ps.filter fun p => p.conds.all fun c =>
    let (c, no) := match c.not? with | some c => (c, true) | none => (c, false)
    match c.eq? with
    | some (_, s, b) => !flags.any fun (s', v) => s == s' && ((b.isConstOf ``Bool.true && v == no) || (b.isConstOf ``Bool.false && v != no))
    | none => true

/-- Flags that never change, such as one that says which of two loops this is. -/
def Loop.flags (l : Loop) (states : Array Expr) (ps : Array Path) : MetaM (Array Expr) := do
  let mut flags := #[]
  for (s, b) in states.zip l.init do
    if b.isConstOf ``Bool.true || b.isConstOf ``Bool.false then flags := flags.push (← mkEq s b)
  repeat
    let left := (outcomes (withFlags states flags ps) "next").foldl (init := flags) fun left p => left.filter fun e => Id.run do
      let some (_, s, b) := e.eq? | return false
      let some i := states.idxOf? s | return false
      let after := (l.after p)[i]!
      return after == s || after == b
    if left.size == flags.size then break
    flags := left
  return flags

/-- Show that a loop with a long pass ends without a panic, from only the
conditions about numbers and lengths. What else a pass does can take very long. -/
def analyzePlain (l : Loop) : TacticM Search := l.withStates fun states => do
  let found ← IO.mkRef #[]
  discard <| onPlainPaths (fun _ => return mkConst ``True) (l.step.beta states) fun e _ => do
    let p : Path := ⟨← (← getPlain).mapM fun h => do instantiateMVars (← inferType h), ← flat e⟩
    unless (← found.get).any fun q => q.conds == p.conds && q.outcome == p.outcome do found.modify (·.push p)
    return mkConst ``True.intro
  let ps ← found.get
  let bad := ps.filter fun p => !(isOutcome p.outcome "next" || isOutcome p.outcome "done")
  -- Most such loops need no facts from one pass to the next. A fact that is not
  -- plain would be no help and could not be proved.
  let known ← if bad.isEmpty then pure #[] else prune (← inductive_ l false states ps #[] ((← comparisons l states ps).filter plain))
  for p in bad do
    unless (← follow false states (known ++ p.conds) #[mkConst ``False])[0]! do throwError "may panic"
  let m? ← decreasing? l false states ps known
  let some m ← (if m?.isSome then pure m? else decreasing? l false states ps known flagMeasures) | throwError "no measure"
  let abs (e : Expr) : TacticM Expr := mkLambdaFVars states e
  return ⟨← ps.mapM fun p => return ⟨← p.conds.mapM abs, ← abs p.outcome⟩, ← known.mapM abs, ← abs m, true⟩

/-- Whether a pass is so long that only `analyzePlain` has a chance. -/
def Loop.long (l : Loop) : TacticM Bool := l.withStates fun states => do
  return (← allPaths (l.step.beta states)).size > 100

/-- The conditions of a path about flags, which are loop variables, as equations. -/
def flagsOf (states : Array Expr) (p : Path) : Array Expr := p.conds.filterMap fun c => do
  let b ← flag? (c.not?.getD c)
  guard (states.contains b)
  if c.not?.isNone then return c
  let (α, _, v) ← c.not?.bind (·.eq?)
  return mkApp3 (mkConst ``Eq [1]) α b (mkConst (if v.isConstOf ``Bool.true then ``Bool.false else ``Bool.true))

/-! ### A loop in a loop

The model of a loop in a loop is one loop with a flag that says whether the inner
one runs. A pass of the inner loop makes its measure smaller. Any other pass
that goes to the inner loop makes that of the outer one smaller. An int cannot hold
the measure of an inner loop times two, so the sum with a large factor for the outer
loop gets smaller on every pass. -/

/-- Measures of an inner loop: what is left of a list that the outer one took. -/
def innerMeasures (l : Loop) (states : Array Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  for s in states do
    unless (← whnfR (← inferType s)).isAppOf ``List do continue
    for i in ← states.filterM isNumber do
      out := out.push (← mkAppM ``Int.toNat #[← mkAppM ``HSub.hSub #[← lengthOf s, ← asInt i]])
  return out ++ (← measures l states)

/-- A number that gets smaller on every pass of a loop in a loop. -/
def nestedMeasure? (l : Loop) (hard : Bool) (states : Array Expr) (ps : Array Path) (facts : Array Expr) : TacticM (Option Expr) := do
  let next := outcomes ps "next"
  for h : i in [0:states.size] do
    unless (← inferType states[i]).isConstOf ``Bool do continue
    for v in [mkConst ``Bool.true, mkConst ``Bool.false] do
      let runs ← mkEq states[i] v
      let (inside, outer) := next.partition fun p => (flagsOf states p).contains runs
      let (stay, leave) := inside.partition fun p => (l.after p)[i]! == v
      let enter := outer.filter fun p => (l.after p)[i]! != states[i]
      if stay.isEmpty || leave.isEmpty || enter.isEmpty then continue
      let some few ← decreasing? l hard states stay facts innerMeasures | continue
      let some many ← decreasing? l hard states outer facts | continue
      let m ← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[toExpr largeFactor, many],
        ← mkAppM ``ite #[runs, ← mkAppM ``HAdd.hAdd #[few, toExpr (1 : Nat)], toExpr (0 : Nat)]]
      if ← next.allM fun p => return (← follow hard states (facts ++ p.conds) #[← mkAppM ``LT.lt #[m.replaceFVars states (l.after p), m]])[0]! then
        return some m
  return none

/-- Show that a loop ends without a panic. -/
def analyze (l : Loop) (hard := false) : TacticM Search := l.withStates fun states => do
  let ps ← allPaths (l.step.beta states)
  let ps ← feasible states (withFlags states (← l.flags states ps) ps)
  let known ← prune (← inductive_ l hard states ps #[] (← comparisons l states ps))
  let m? ← decreasing? l hard states ps known
  -- A pass that panics has to be impossible.
  let bad := ps.filter fun p => !(isOutcome p.outcome "next" || isOutcome p.outcome "done")
  let mut guesses := #[]
  for p in bad do
    for conds in [p.conds, p.conds[1:].toArray] do
      guesses := guesses.push (← conds.foldrM (mkArrow · ·) (mkConst ``False))
  let mut facts := known
  for p in bad do
    unless (← follow hard states (known ++ p.conds) #[mkConst ``False])[0]! do
      facts := known ++ (← prune (← inductive_ l hard states ps known guesses))
      unless (← follow hard states (facts ++ p.conds) #[mkConst ``False])[0]! do throwError "may panic"
  let some m ← (match m? with
    | some m => pure (some m)
    | none => do
      if let some m ← decreasing? l hard states ps facts then pure (some m)
      else if let some m ← nestedMeasure? l hard states ps facts then pure (some m)
      else decreasing? l hard states ps facts (constantMeasures ps)) | throwError "no measure"
  let abs (e : Expr) : TacticM Expr := mkLambdaFVars states e
  return ⟨← ps.mapM fun p => return ⟨← p.conds.mapM abs, ← abs p.outcome⟩, ← facts.mapM abs, ← abs m, false⟩

/-! ### Loops one after the other

If a function has two loops in a row, the model is one loop with a flag that says
which of them runs. A fact about one of them needs that flag as a condition. -/

/-- One of the loops: the flags that are on or off in it, the paths that stay in
it, and the values that the loop variables can have when it starts. -/
structure Phase where
  flags : Array Expr
  paths : Array Path
  starts : Array (Array Expr)
  deriving Inhabited

/-- Whether loop variables with these values can be in the loop with these flags. -/
def flagsHold (states flags values : Array Expr) : Bool := flags.all fun c => Id.run do
  let (c, no) := match c.not? with | some c => (c, true) | none => (c, false)
  let some (_, b, v) := c.eq? | return false
  let now := b.replaceFVars states values
  return if now.isConstOf ``Bool.true || now.isConstOf ``Bool.false then (now == v) != no else now == b

/-- The loops that are in this one, in the order in which they run. Gives none
if there is only one, or if they do not follow each other. -/
def Loop.phases (l : Loop) (states : Array Expr) (ps : Array Path) : Array Phase := Id.run do
  let next := outcomes ps "next"
  let mut all : Array (Array Expr) := #[]
  for p in ps do
    let flags := flagsOf states p
    unless flags.isEmpty || all.contains flags do all := all.push flags
  if all.size < 2 then return #[]
  let mut out := #[]
  let some first := all.find? (flagsHold states · l.init) | return #[]
  let mut flags := first
  let mut starts := #[l.init]
  for _ in [0:all.size] do
    let (stay, leave) := (next.filter (flagsOf states · == flags)).partition fun p => flagsHold states flags (l.after p)
    out := out.push ⟨flags, stay, starts⟩
    let some p := leave[0]? | return out
    let some flags' := all.find? (flagsHold states · (l.after p)) | return #[]
    unless leave.all fun p => flagsHold states flags' (l.after p) do return #[]
    if out.any (·.flags == flags') then return #[]
    -- What the loop before does not change is what it was.
    starts := leave.map fun p => l.after p
    flags := flags'
  return out

/-- Facts that may hold before every pass of one of several loops. -/
def phaseComparisons (l : Loop) (states : Array Expr) (phases : Array Phase) : MetaM (Array Expr) := do
  let mut out := #[]
  for ph in phases do
    let under (e : Expr) : MetaM Expr := ph.flags.foldrM (mkArrow · ·) e
    let start := ph.starts[0]!
    -- What this loop keeps, if it does not depend on the one before.
    for i in [0:states.size] do
      if ph.paths.all fun p => (l.after p)[i]! == states[i]! then
        if ph.starts.all fun s => s[i]! == start[i]! then
          unless states.any (start[i]!.containsFVar ·.fvarId!) do
            out := out.push (← under (← mkEq states[i]! start[i]!))
            unless (← inferType start[i]!).isConstOf ``Int do
              if let (some n, some k) := (← size? states[i]!, ← size? start[i]!) then out := out.push (← under (← mkEq n k))
    let kept := (states.zipIdx.filter fun (s, i) => ph.paths.all fun p => (l.after p)[i]! == s).map (·.1)
    let mut others ← sizes l.inputs
    for s in kept do if (← inferType s).isConstOf ``Int then others := others.push s
    for i in [0:states.size] do
      let s := states[i]!
      if kept.contains s then continue
      let some n ← size? s | continue
      let type ← inferType n
      let mut against := others
      if let some x ← size? start[i]! then unless states.any (x.containsFVar ·.fvarId!) do against := against.push x
      for x in against do
        unless ← isDefEq (← inferType x) type do continue
        for e in #[← mkAppM ``LE.le #[n, x], ← mkAppM ``LE.le #[x, n], ← mkAppM ``LT.lt #[n, x]] do out := out.push (← under e)
  return out

/-- A number that gets smaller on every pass, also when the next loop starts. -/
def phaseMeasure? (l : Loop) (hard : Bool) (states : Array Expr) (ps : Array Path) (phases : Array Phase) (facts : Array Expr) : TacticM (Option Expr) := do
  let mut rest : Option Expr := none
  let mut later := toExpr (0 : Nat)
  for ph in phases.reverse do
    let some m ← (if ph.paths.isEmpty then pure (some (toExpr (0 : Nat))) else decreasing? l hard states ph.paths facts) | return none
    let all ← mkAppM ``HAdd.hAdd #[m, later]
    rest := some <| ← match rest with
      | none => pure all
      | some rest => mkAppM ``ite #[conj ph.flags, all, rest]
    -- More than any pass of this loop.
    let first := m.replaceFVars states ph.starts[0]!
    if states.any (first.containsFVar ·.fvarId!) then return none
    later ← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[first, toExpr (1 : Nat)], later]
  let some m := rest | return none
  for p in ps do
    unless isOutcome p.outcome "next" do continue
    unless (← follow hard states (facts ++ p.conds) #[← mkAppM ``LT.lt #[m.replaceFVars states (l.after p), m]])[0]! do return none
  return some m

/-- Show that several loops in a row end without a panic. -/
def analyzePhases (l : Loop) : TacticM Search := l.withStates fun states => do
  let ps ← feasible states (← allPaths (l.step.beta states))
  let phases := l.phases states ps
  if phases.isEmpty then throwError "no loops in a row"
  -- Leave out the numbers that no pass uses.
  let used := (outcomes ps "next").flatMap (·.conds)
  let inputs ← l.inputs.filterM fun x => return !(← inferType x).isConstOf ``Int || used.any (·.containsFVar x.fvarId!)
  -- How long the lists and maps are that it builds matters only later.
  let built := states.zipIdx.filterMap fun (s, i) =>
    if (outcomes ps "next").any fun p => let x := (l.after p)[i]!; x != s && x.containsFVar s.fvarId! then some s else none
  let about (e : Expr) : Bool := (e.find? fun e => e.isAppOfArity ``List.length 2 && built.contains e.appArg!).isSome
  let guesses := (← comparisons { l with inputs } states ps) ++ (← phaseComparisons l states phases)
  let known ← prune (← inductive_ l false states ps #[] (guesses.filter (!about ·)))
  for p in ps do
    if isOutcome p.outcome "next" || isOutcome p.outcome "done" then continue
    unless (← follow false states (known ++ p.conds) #[mkConst ``False])[0]! do throwError "may panic"
  let some m ← phaseMeasure? l false states ps phases known | throwError "no measure"
  let abs (e : Expr) : TacticM Expr := mkLambdaFVars states e
  return ⟨← ps.mapM fun p => return ⟨← p.conds.mapM abs, ← abs p.outcome⟩, ← known.mapM abs, ← abs m, false⟩

/-- The facts that hold before every pass, and a proof of `∃ r, Reaches M facts r init`. -/
def proveEnds (l : Loop) (S R view M : Expr) (search : Search) : TacticM (Expr × Expr) := do
  let (facts, m) := (search.facts, search.measure)
  let settle := if search.plain then settlePlain else settleFact
  let n := l.init.size
  let I ← l.withStates fun ss => forStates S ss (conj (facts.map (·.beta ss)))
  let mT ← onTuple S n m
  let pass ← l.withStates fun ss => do
    let known := conj (facts.map (·.beta ss))
    let body ← withFacts known fun _ => do
      let s ← tuple ss
      let goal (e : Expr) : MetaM Expr := return mkAppN (mkConst ``Good) #[S, R, I, mT, s, view.beta #[e]]
      let leaf (e : Expr) : TacticM Expr := do
          if isOutcome e "next" then
            let after ← outcomeArgs e
            settle (mkAnd (conj (facts.map (·.beta after))) (← mkAppM ``LT.lt #[m.beta after, m.beta ss]))
          else if isOutcome e "done" then return mkConst ``True.intro
          else settle (mkConst ``False)
      let e := l.step.beta ss
      if search.plain then onPlainPaths goal e fun e _ => leaf e else onPaths goal leaf e
    mkLambdaFVars ss body
  let first ← settle (conj (facts.map (·.beta l.init)))
  return (I, mkAppN (mkConst ``ends) #[S, R, M, I, mT, ← onTuple S n pass, ← tuple l.init, first])

/-! ### Relating runs -/

def dedupe [BEq α] (es : Array α) : Array α := es.foldl (fun out e => if out.contains e then out else out.push e) #[]

/-- `values = results`, one equation for each result. -/
def equations (values results : Array Expr) : MetaM (Array Expr) :=
  (values.zip results).mapM fun (x, r) => mkEq x r

/-- The proposition `a → b`, or a simpler one. -/
def implies (a b : Expr) : MetaM Expr :=
  if b.isConstOf ``True then pure b else if b.isConstOf ``False then pure (mkNot a) else mkArrow a b

/-- What is known when a loop does a pass. -/
structure At where
  ran : Ran
  states : Array Expr
  paths : Array Path

def At.next (a : At) : Array Path := outcomes a.paths "next"
def At.done (a : At) : Array Path := outcomes a.paths "done"
def At.facts (a : At) (states := a.states) : Array Expr := (a.ran.search.facts ++ a.ran.fromEnd ++ a.ran.fromCalls ++ a.ran.stored ++ a.ran.mapped).map (·.beta states)
def At.after (a : At) (p : Path) : Array Expr := a.ran.loop.after p
def At.init (a : At) : Array Expr := a.ran.loop.init

/-- The facts as `C` says them. -/
def At.known (a : At) (states := a.states) : Expr :=
  (#[a.ran.fromEnd, a.ran.fromCalls] ++ a.ran.stored.map (#[·]) ++ #[a.ran.mapped]).foldl (init := conj (a.ran.search.facts.map (·.beta states))) fun known more =>
    if more.isEmpty then known else mkAnd known (conj (more.map (·.beta states)))

/-- What is known when a pass takes a path. -/
def At.along (a : At) (p : Path) : MetaM (Array Expr) := do
  if isOutcome p.outcome "next" then return p.conds ++ a.facts (a.after p)
  return p.conds ++ (← equations p.outcome.getAppArgs a.ran.results)

def Ran.withPass (r : Ran) (use : At → TacticM Expr) : TacticM Expr := r.loop.withStates fun ss => do
  use ⟨r, ss, ← feasible ss (r.search.paths.map (·.at ss)) fun c => !ss.any (c.containsFVar ·.fvarId!)⟩

/-- The variables that a pass can change, with their first values. -/
def moving (l : Loop) (states : Array Expr) (next : Array Path) : Array (Expr × Expr) :=
  (states.zip l.init).zipIdx.filterMap fun (x, i) =>
    if next.all fun p => (l.after p)[i]! == states[i]! then none else some x

def At.moving (a : At) : Array (Expr × Expr) := RuleLoop.moving a.ran.loop a.states a.next

/-- Whether `e` is an element of a list, or a part of one. -/
partial def isElement (e : Expr) : MetaM Bool := do
  if e.isAppOf ``Option.getD then return true
  match e with
  | .proj _ _ e => isElement e
  | .app _ x =>
    let some f := e.getAppFn.constName? | return false
    if (← getEnv).isProjectionFn f || #[``BitVec.toNat, ``BitVec.toInt, ``BitVec.ofNat, ``Int.ofNat, ``Nat.cast].contains f then isElement x else return false
  | _ => return false

/-- The variables that can be an index. One that takes the value of an element,
such as the largest so far, is not. -/
def At.indexes (a : At) : MetaM (Array Expr) := do
  let mut out := #[]
  for s in a.states, i in [0:a.states.size] do
    unless ← a.next.anyM fun p => isElement (a.after p)[i]! do out := out.push s
  return out

/-- Says that a loop has done a pass, if it has a counter. -/
def At.started (a : At) : MetaM (Array Expr) := do
  for (s, start) in a.moving do
    let i := a.states.idxOf s
    let same := a.next.all fun p => (a.after p)[i]! == (a.after a.next[0]!)[i]!
    if same && (← inferType s).isConstOf ``Int then return #[← mkAppM ``LT.lt #[start, s]]
  return #[]

/-- Compare two values of one type. -/
def compareTwo (x y : Expr) : MetaM (Array Expr) := do
  let t ← inferType x
  unless ← isDefEq t (← inferType y) do return #[]
  let mut out := #[← mkEq x y]
  if ← isNumber x then
    out := (out.push (← mkAppM ``LE.le #[x, y])).push (← mkAppM ``LE.le #[y, x])
    if t.isConstOf ``Int then
      for (a, b) in [(x, y), (y, x)] do
        out := out.push (← mkEq a (← mkAppM ``HAdd.hAdd #[b, toExpr (1 : Int)]))
  return out

/-- Replace results by the values that a path returns. -/
partial def substitute (e : Expr) (results values : Array Expr) : MetaM Expr := do
  let e := (e.replaceFVars results values).headBeta
  Meta.transform e (post := fun e => do
    if let some (_, a, b) := e.eq? then
      for (x, value) in [(a, b), (b, a)] do
        if value.isConstOf ``Bool.true then return .done (← meaning x)
        if value.isConstOf ``Bool.false then return .done (mkNot (← meaning x))
    if let some a := e.not? then
      if a.isConstOf ``True then return .done (mkConst ``False)
      if a.isConstOf ``False then return .done (mkConst ``True)
    return .done e)

/-- What `goal` says at each end of a loop. -/
def At.ends (a : At) (goal : Expr) : MetaM (Array (Path × Expr)) := do
  let mut out := #[]
  for p in a.done do
    let g ← substitute goal a.ran.results p.outcome.getAppArgs
    unless g.isConstOf ``True do out := out.push (p, g)
  return out

/-- Weaker versions of a goal that has to hold after the conditions `conds`:
under these conditions, and for the elements that the loop is done with. -/
def weaker (inputs states conds : Array Expr) (goal : Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  for cs in [conds, conds[1:].toArray] do out := out.push (← cs.foldrM implies goal)
  for q in conjuncts goal do
    unless q.isConstOf ``False do out := out.push q
    for i in inputs do
      for s in states do
        if (← inferType s).isConstOf ``Int then
          out := (out.push (← implies (← mkAppM ``LT.lt #[i, s]) q)).push (← implies (← mkAppM ``LE.le #[i, s]) q)
  return out

/-- Use a loop variable where a guess has a size, because most loops have dealt
with that many elements when they are at that index. -/
def atIndex (sizes indexes : Array Expr) (guess : Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  for n in sizes do
    -- Most zeros in a guess are not sizes.
    if number? n == some 0 then continue
    unless (guess.find? (· == n)).isSome && (← inferType n).isConstOf ``Int do continue
    -- A guess for the elements before an index already compares with it.
    if guess.isArrow && guess.bindingDomain!.getAppArgs.contains n then continue
    -- The place of an element is not a size either.
    if (guess.find? fun e => (element? e).any fun (_, i) => (i.find? (· == n)).isSome).isSome then continue
    for i in indexes do
      unless (← inferType i).isConstOf ``Int do continue
      for v in [i, ← mkAppM ``HAdd.hAdd #[i, toExpr (1 : Int)]] do out := out.push (put guess n v)
  return out

/-- How large a number can get that passes multiply, as in `delay *= 2`, if the
loop counts its passes and the number starts below a constant that is known. -/
def At.growth (a : At) : TacticM (Array Expr) := do
  let next := a.next
  let mut counters := #[]
  let mut factors := #[]
  for (s, start) in a.moving do
    unless (← inferType s).isConstOf ``Int do continue
    let i := a.states.idxOf s
    let after := next.map fun p => (a.after p)[i]!
    let plus ← mkAppM ``HAdd.hAdd #[s, toExpr (1 : Int)]
    if start.int? == some 0 then
      let ok ← next.allM fun p => do return (← follow false a.states (a.facts ++ (← a.along p)) #[← mkEq (a.after p)[i]! plus])[0]!
      if ok then counters := counters.push s
    for v in after do
      let some c := (argsFirst v #[]).findSome? fun e => do
          let (``HMul.hMul, #[_, _, _, _, x, y]) := e.getAppFnArgs | none
          if x == s then number? y else if y == s then number? x else none
        | continue
      if c > 1 && c ≤ 1000 then factors := factors.push (s, start, c.toNat)
  if counters.isEmpty || factors.isEmpty then return #[]
  let mut limits : Array Int := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || !plain d.type then continue
    for e in argsFirst d.type #[] do
      if let some n := number? e then unless limits.contains n || n ≤ 0 do limits := limits.push n
  let mut out := #[]
  for (s, start, c) in factors do
    let mut most := number? start
    if most.isNone then
      for n in limits.qsort (· < ·) do
        if (← outside a.states <| follow false #[] #[] #[← mkAppM ``LE.le #[start, toExpr n]])[0]! then most := some n; break
    let some limit := most | continue
    for i in counters do
      out := out.push (← mkAppM ``LE.le #[s, ← mkAppM ``HMul.hMul #[toExpr limit, mkApp2 (mkConst ``grown) (toExpr c) i]])
  return out

/-- What `goal` says about a loop variable to which the code adds something once
the loop has ended, as in `return out + "…"`. -/
def At.unjoined (a : At) (goal : Expr) : Array Expr := Id.run do
  let mut out := #[]
  for (s, _) in a.moving do
    let short := goal.replace fun e => do
      let (``HAppend.hAppend, #[_, _, _, _, x, y]) := e.getAppFnArgs | none
      if x == s && !a.states.any (y.containsFVar ·.fvarId!) then some s else none
    if short != goal then out := out ++ conjuncts short
  return out

/-- Guesses for a loop that goes on by itself until `goal` has to hold. -/
def At.guesses (a : At) (level : Nat) (inputs : Array Expr) (goal : Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  for (p, g) in ← a.ends goal do
    out := out.push g
    out := out ++ a.unjoined g
    if level != 0 then
      let indexes ← a.indexes
      let less ← weaker inputs indexes p.conds g
      out := out ++ less
      -- A count of what a loop has seen compares with the index instead of the size.
      for g in dedupe less do out := out ++ (← atIndex (← sizes a.ran.loop.inputs) ((a.moving.map (·.1)).filter indexes.contains) g)
  let lengths ← sizes a.ran.loop.inputs
  for (s, start) in a.moving do
    out := out.push (← mkEq s start)
    -- A pass often sets a flag, such as a pointer that is not nil from then on.
    if start.isConstOf ``Bool.false then
      out := out ++ (← (← a.started).mapM (mkArrow · (← mkEq s (mkConst ``Bool.true))))
    for n in lengths do out := out ++ (← compareTwo s n)
    for r in a.ran.results do
      if ← isDefEq (← inferType r) (← inferType s) then out := out.push (← mkArrow (← mkEq s r) goal)
  return out

/-- The guesses that hold after each of `entrances` and that every pass keeps. -/
def At.keeps (a : At) (hard : Bool) (guesses : Array Expr) (vars : Array Expr) (entrances : Array (Array Expr × Array Expr)) :
    TacticM (Array Expr) := do
  let mut left := dedupe (guesses.filter (!·.isConstOf ``True))
  for (hyps, after) in entrances do
    left := keep left (← follow hard vars hyps (left.map (·.replaceFVars a.states after)))
  prune (← keptBy hard a.states a.facts left (← a.next.mapM fun p => return { p with conds := ← a.along p }))

/-- Prove `Keeps C r I goal` for every pass, where `I` says `facts`. -/
def At.proveKeeps (a : At) (facts : Array Expr) (goal : Expr) : TacticM (Expr × Expr) := do
  let r := a.ran
  let I ← forStates r.S a.states (conj facts)
  let body ← withFacts a.known fun _ => withFacts (conj facts) fun _ =>
    onPaths (fun e => do return mkAppN (mkConst ``Keeps) #[r.S, r.R, r.C, ← tuple r.results, I, goal, r.view.beta #[e]])
      (fun e => do
        let args ← outcomeArgs e
        if isOutcome e "next" then settleFact (← mkArrow (a.known args) (conj (facts.map (·.replaceFVars a.states args))))
        else if isOutcome e "done" then settleFact (← mkArrow (← mkEq (← tuple args) (← tuple r.results)) goal)
        else return mkConst ``True.intro) (r.loop.step.beta a.states)
  return (I, ← onTuple r.S a.states.size (← mkLambdaFVars a.states body))

/-- Add facts about the results that hold before every pass because they hold at
the end, such as that a count never gets smaller. -/
def Ran.withBack (r : Ran) : TacticM Ran := r.loop.withStates fun ss => do
  let a : At := ⟨r, ss, r.search.paths.map (·.at ss)⟩
  let mut left := #[]
  -- A best element so far may come with a flag, such as a pointer that is not nil.
  let mut found := #[]
  for (s, start) in a.moving do
    if start.isConstOf ``Bool.false then found := found.push (← mkEq s (mkConst ``Bool.true))
  for (s, _) in a.moving do
    for x in r.results do
      unless ← isDefEq (← inferType s) (← inferType x) do continue
      if ← isNumber s then
        for order in #[← mkAppM ``LE.le #[s, x], ← mkAppM ``LE.le #[x, s]] do
          left := left.push order ++ (← ((← a.started) ++ found).mapM (mkArrow · order))
      else if (← inferType s).isConstOf ``Bool then
        for b in [``Bool.true, ``Bool.false] do
          left := left.push (← mkArrow (← mkEq s (mkConst b)) (← mkEq x (mkConst b)))
  for p in a.done do left := keep left (← follow false ss (a.facts ++ (← a.along p)) left)
  repeat
    let before := left
    for p in a.next do
      left := keep left (← follow false ss (a.facts ++ before.map (·.replaceFVars ss (a.after p)) ++ (← a.along p)) left)
    if left.size == before.size then break
  if left.isEmpty then return r
  let P ← forStates r.S ss (conj left)
  let result ← tuple r.results
  let body ← withFacts a.known fun _ =>
    onPaths (fun e => do return mkAppN (mkConst ``Back) #[r.S, r.R, r.C, result, P, ← tuple ss, r.view.beta #[e]])
      (fun e => do
        let args ← outcomeArgs e
        if isOutcome e "next" then
          settleFact (← mkArrow (a.known args) (← mkArrow (conj (left.map (·.replaceFVars ss args))) (conj left)))
        else if isOutcome e "done" then settleFact (← mkArrow (← mkEq (← tuple args) result) (conj left))
        else return mkConst ``True.intro) (r.loop.step.beta ss)
  let pass ← onTuple r.S ss.size (← mkLambdaFVars ss body)
  let proof := mkAppN (mkConst ``back) #[r.S, r.R, r.M, r.C, ← tuple a.init, result, P, pass, r.proof]
  let C ← withLocalDeclD `x r.S fun x => mkLambdaFVars #[x] (mkAnd (r.C.beta #[x]) (P.beta #[x]))
  return { r with C, proof, fromEnd := ← left.mapM (mkLambdaFVars ss ·) }

/-- A walk through a list: the index that a pass looks at, as a function of the
loop variables, whether it goes up, and what is true for the elements that the
loop goes past. -/
structure Walk where
  up : Bool
  index : Expr
  passed : Expr

/-- The walks in a loop. -/
def At.walks (a : At) : TacticM (Array Walk) := do
  let next := a.next
  if next.isEmpty then return #[]
  let mut indexes := #[]
  for c in next[0]!.conds do
    for e in argsFirst c #[] do
      if let some (_, i) := element? e then
        if let (``Int.toNat, #[v]) := i.getAppFnArgs then
          if a.states.any (v.containsFVar ·.fvarId!) && !indexes.contains v then indexes := indexes.push v
  let fixed := (a.states.zipIdx.filter fun (s, i) => next.all fun p => (a.after p)[i]! == s).map fun (s, i) => (s, a.init[i]!)
  let mut out := #[]
  for v in indexes do
    let i := mkApp (mkConst ``Int.toNat) v
    let passed? ← withLocalDeclD `j (mkConst ``Nat) fun j => do
      let mut shared? := none
      for p in next do
        -- A condition can also use the index in another way, such as for the element before.
        let j' ← mkAppOptM ``Nat.cast #[mkConst ``Int, none, j]
        let conds := p.conds.map fun c =>
          let c' := put c i j
          (if c' != c && v.isFVar then put c' v j' else c').replaceFVars (fixed.map (·.1)) (fixed.map (·.2))
        let conds := conds.filter fun c => c.containsFVar j.fvarId! && !a.states.any (c.containsFVar ·.fvarId!)
        shared? := some <| match shared? with
          | some shared => shared.filter conds.contains
          | none => conds
      let some shared := shared? | return none
      if shared.isEmpty then return none
      return some (← mkLambdaFVars #[j] (conj shared))
    let some passed := passed? | continue
    let mut (up, down) := (true, true)
    for p in next do
      let v' := v.replaceFVars a.states (a.after p)
      let one := toExpr (1 : Int)
      let ok ← follow false a.states (a.facts ++ (← a.along p)) #[← mkAppM ``LE.le #[v, v'], ← mkAppM ``LE.le #[v', ← mkAppM ``HAdd.hAdd #[v, one]],
        ← mkAppM ``LE.le #[v', v], ← mkAppM ``LE.le #[v, ← mkAppM ``HAdd.hAdd #[v', one]]]
      up := up && ok[0]! && ok[1]!
      down := down && ok[2]! && ok[3]!
    if up != down then out := out.push ⟨up, v, passed⟩
  return out

/-- Use an equation everywhere. -/
elab "use_equation " h:ident : tactic => do
  let h ← withMainContext (elabTerm h none)
  replaceBy (pure h)

syntax "stored" : tactic
macro_rules
  | `(tactic| stored) => `(tactic| first
    | known
    | with_reducible rfl
    | (refine And.intro ?_ ?_ <;> stored)
    | (refine Or.inl ?_; stored)
    | (refine Or.inr ?_; stored))

/-- A list that a loop changes, one element after the other: it is the list
number `leaf` in the loop variable `state` and was `first`. A pass looks at the
index `index`, which was `start`, and `Q` is true for each element after that.
`zero` is the value of a read outside the list. -/
structure Store where
  state : Nat
  leaf : Nat
  type : Expr
  list : Expr
  first : Expr
  index : Expr
  start : Expr
  zero : Expr
  Q : Expr

def getAt (l i : Expr) : MetaM Expr := mkAppM ``GetElem?.getElem? #[l, i]

def Store.place (s : Store) : Expr := mkApp (mkConst ``Int.toNat) s.index

/-- What a pass that turns the list into `e` stores at the index: nothing, or a
value. Gives none if the pass does something else. -/
def Store.stored? (list place e : Expr) : Option (Option Expr) :=
  if e == list then some none else (readBack.last? list place e).map some

/-- The lists that a loop goes through and changes on the way up. -/
def At.stores (a : At) : TacticM (Array Store) := do
  let next := a.next
  let fixed := (a.states.zipIdx.filter fun (_, i) => next.all fun p => (a.after p)[i]! == a.states[i]!).map fun (s, i) => (s, a.init[i]!)
  let mut out := #[]
  for i in [0:a.states.size] do
    let (now, first) := (← leaves a.states[i]!, ← leaves a.init[i]!)
    let after ← next.mapM fun p => leaves (a.after p)[i]!
    for k in [0:now.size] do
      let (l, l₀) := (now[k]!, first[k]!)
      let some (α, v) := after.findSome? fun xs => do
          let (``List.set, #[α, _, i, _]) := xs[k]!.getAppFnArgs | none
          let (``Int.toNat, #[v]) := i.getAppFnArgs | none
          if (readBack.last? l i xs[k]!).isSome then some (α, v) else none
        | continue
      let place := mkApp (mkConst ``Int.toNat) v
      unless after.all fun xs => (Store.stored? l place xs[k]!).isSome do continue
      let some d ← zero? α | continue
      let up ← next.allM fun p => do
        let v' := v.replaceFVars a.states (a.after p)
        return (← follow false a.states (a.facts ++ (← a.along p)) #[← mkEq v' (← mkAppM ``HAdd.hAdd #[v, toExpr (1 : Int)])])[0]!
      unless up do continue
      let old ← getAt l place
      let Q? ← withLocalDeclsDND #[(`j, mkConst ``Nat), (`x, α)] fun ys => do
        let #[j, x] := ys | throwError "no variables"
        let (new, j') := (← getAt l₀ j, ← mkAppOptM ``Nat.cast #[mkConst ``Int, none, j])
        -- The same about the index `j`, if it says nothing about other loop variables.
        let general (e : Expr) : Option Expr :=
          let e := (put (put (put (readBack l place e) old new) place j) v j').replaceFVars (fixed.map (·.1)) (fixed.map (·.2))
          if a.states.any (e.containsFVar ·.fvarId!) then none else some e
        let mut cases := #[]
        for (p, xs) in next.zip after do
          let value ← match (Store.stored? l place xs[k]!).get! with
            | some y => pure y
            | none => mkAppM ``Option.getD #[old, d]
          let mut facts := (p.conds.filterMap general).filter fun c => c.containsFVar j.fvarId! && (next.size > 1 || !plain c)
          let mut says := false
          for (part, y) in (← leaves x).zip (← leaves value) do
            if let some y := general y then
              facts := facts.push (← mkEq part y)
              says := true
          let fact := if says then conj facts else mkConst ``True
          unless cases.contains fact do cases := cases.push fact
        if cases.contains (mkConst ``True) then return none
        return some (← mkLambdaFVars ys (cases.pop.foldr mkOr cases.back!))
      let some Q := Q? | continue
      let mut start := v.replaceFVars a.states a.init
      unless start.hasFVar || start.hasMVar do
        start := toExpr (← unsafe Meta.evalExpr Int (mkConst ``Int) start)
      out := out.push ⟨i, k, α, l, l₀, v, start, d, Q⟩
  return out

/-- `Wrote` for the list `l` before a pass that looks at the index `v`. -/
def Store.wrote (s : Store) (v l : Expr) : Expr := mkAppN (mkConst ``Wrote) #[s.type, s.start, v, s.first, l, s.zero, s.Q]

/-- Whether the loop starts at the first element, as most do. -/
def Store.atFirst (s : Store) : Bool := s.start.int? == some 0

/-- What `Wrote.parts` or `Wrote.all` says about the list `l` up to the index `hi`. -/
def Store.says (s : Store) (hi l : Expr) : MetaM Expr := do
  let each (lo hi Q : Expr) : MetaM Expr := do
    withLocalDeclD `j (mkConst ``Nat) fun j => do
      let x ← mkAppM ``Option.getD #[← getAt l j, s.zero]
      return mkApp3 (mkConst ``Each) lo hi (← mkLambdaFVars #[j] (← openFields (Q.beta #[j, x])))
  let same ← withLocalDeclsDND #[(`j, mkConst ``Nat), (`x, s.type)] fun ys => do
    mkLambdaFVars ys (← mkEq ys[1]! (← mkAppM ``Option.getD #[← getAt s.first ys[0]!, s.zero]))
  let before ← if s.atFirst then pure #[] else pure #[← each (toExpr (0 : Int)) s.start same]
  return conj (before ++ #[← mkEq (← mkAppM ``List.length #[l]) (← mkAppM ``List.length #[s.first]), ← each s.start hi s.Q,
    ← each hi (← lengthOf s.first) same])

/-- Prove `Wrote` after a pass that goes on with the loop variables `args` from
the proof `h` of what it says before that. -/
def At.keepsStore (a : At) (s : Store) (h : Expr) (args : Array Expr) : TacticM Expr := do
  let some y := Store.stored? s.list s.place (← leaves args[s.state]!)[s.leaf]! | throwError "another list"
  let up ← settleFact (← mkEq (s.index.replaceFVars a.states args) (← mkAppM ``HAdd.hAdd #[s.index, toExpr (1 : Int)]))
  let old ← getAt s.list s.place
  let value ← match y with | some y => pure y | none => mkAppM ``Option.getD #[old, s.zero]
  let same ← mkEq old (← getAt s.first s.place)
  let q ← proveBy (← mkArrow same (← openFields (s.Q.beta #[s.place, value])))
    `(tactic| (intro same; use_equation same; forget_runs; first | stored | (loop_facts <;> first | stored | loop_close)))
  let q ← mkExpectedTypeHint q (← mkArrow same (s.Q.beta #[s.place, value]))
  if y.isNone then return ← mkAppM ``Wrote.keep #[h, up, q]
  let inside ← settleFact (← mkAppM ``LT.lt #[s.index, ← lengthOf s.list])
  let once ← mkAppM ``Wrote.set #[h, up, inside, q]
  let (now, l) := (← mkAppM ``List.set #[s.list, s.place, value], (← leaves args[s.state]!)[s.leaf]!)
  if l == now then return once
  -- The pass stored something there more than once.
  let same ← proveBy (← mkArrow (← mkAppM ``LT.lt #[s.place, ← mkAppM ``List.length #[s.list]]) (← mkEq now l))
    `(tactic| (intro h; simp only [List.set_set, read_back _ _ h]))
  let same := mkApp same (← settleFact (← mkAppM ``LT.lt #[s.place, ← mkAppM ``List.length #[s.list]]))
  let motive ← withLocalDeclD `l (← inferType s.list) fun l => do mkLambdaFVars #[l] (s.wrote (s.index.replaceFVars a.states args) l)
  mkEqMP (← mkCongrArg motive same) (← mkExpectedTypeHint once (motive.beta #[now]))

/-- The proof of `Wrote` before the first pass. -/
def At.startsStore (a : At) (s : Store) : TacticM Expr := outside a.states do
  mkAppM ``Wrote.start #[s.first, s.zero, s.Q, ← settleFact (← mkAppM ``LE.le #[toExpr (0 : Int), s.start]),
    ← settleFact (← mkEq (s.index.replaceFVars a.states a.init) s.start)]

/-- What the loop stored in the result `final`, which is number `place` of the
results and their fields, with a proof. -/
def At.written (a : At) (s : Store) (final : Expr) (place : Nat) (fields_ : Array Expr) : TacticM (Option (Expr × Expr)) := do
  let r := a.ran
  -- Where the loop can end.
  let enough (e : Expr) : MetaM Expr := do
    return mkOr (← mkAppM ``LE.le #[s.index, e]) (← mkAppM ``LE.le #[← lengthOf s.list, e])
  let mut ends := #[← lengthOf s.first]
  for x in fields_ ++ (← sizes r.loop.inputs) do if (← inferType x).isConstOf ``Int then ends := ends.push x
  for p in a.done do
    let ok ← follow false a.states (a.facts ++ (← a.along p)) (← ends.flatMapM fun e => return #[← mkAppM ``LE.le #[e, s.index], ← enough e])
    ends := (ends.zipIdx.filter fun (_, i) => ok[2 * i]! && ok[2 * i + 1]!).map (·.1)
  let some e := ends[0]? | return none
  limited 100000 (otherwise := none) do
    let wrote := s.wrote s.index s.list
    let I ← forStates r.S a.states wrote
    let G ← s.says e final
    let motive ← withLocalDeclD `l (← inferType s.list) fun l => do mkLambdaFVars #[l] (← s.says e l)
    let part ← withLocalDeclD `x r.R fun x => do
      mkLambdaFVars #[x] (← (← fields r.results.size x).flatMapM (leaves ·))[place]!
    let body ← withFacts a.known fun _ => withFacts wrote fun h =>
      onPaths (fun e => do return mkAppN (mkConst ``Keeps) #[r.S, r.R, r.C, ← tuple r.results, I, G, r.view.beta #[e]])
        (fun x => do
          let args ← outcomeArgs x
          if isOutcome x "next" then withFacts (a.known args) fun _ => a.keepsStore s h args
          else if isOutcome x "done" then withFacts (← mkEq (← tuple args) (← tuple r.results)) fun same => do
            let parts ← mkAppM (if s.atFirst then ``Wrote.all else ``Wrote.parts) #[h, e, ← settleFact (← mkAppM ``LE.le #[e, s.index]), ← settleFact (← enough e)]
            let same ← mkExpectedTypeHint (← mkCongrArg part same) (← mkEq s.list final)
            mkEqMP (← mkCongrArg motive same) (← mkExpectedTypeHint parts (motive.beta #[s.list]))
          else return mkConst ``True.intro) (r.loop.step.beta a.states)
    let pass ← onTuple r.S a.states.size (← mkLambdaFVars a.states body)
    return some (G, mkAppN (mkConst ``alone) #[r.S, r.R, r.M, r.C, ← tuple a.init, ← tuple r.results, I, G, pass, r.proof, ← a.startsStore s])

/-- Whether this is a list without elements, as `make([]int, 0, n)` gives. -/
def startsEmpty (l : Expr) : MetaM Bool := do
  if l.isAppOf ``List.nil then return true
  let (``List.replicate, #[_, n, _]) := l.getAppFnArgs | return false
  if n.hasFVar || n.hasMVar then return false
  return (← whnf n).nat? == some 0 || (← whnf n).rawNatLit? == some 0

/-- The indexes of the elements that `e` reads. -/
def elementsIn (e : Expr) : Array Expr := Id.run do
  let mut out := #[]
  let mut todo := #[e]
  while !todo.isEmpty do
    let e := todo.back!
    todo := todo.pop
    if let (``GetElem?.getElem?, #[_, _, _, _, _, _, i]) := e.getAppFnArgs then
      if !i.hasLooseBVars && !out.contains i then out := out.push i
    todo := todo ++ (e.getAppArgs.push e.getAppFn).filter (·.isApp)
  return out

/-- A list that a loop builds by appending elements: it is the list number `leaf`
in the loop variable `state` and was `first`. `Q` is true for each new element
and its place, and `zero` is the value of a read outside the list. If every pass
appends one, `link` says how the length follows from the loop's index, and
`places` are the indexes that a pass uses for the place of the new element. -/
structure Growth where
  state : Nat
  leaf : Nat
  type : Expr
  list : Expr
  first : Expr
  zero : Expr
  Q : Expr
  link : Expr
  places : Array Expr
  bytes : Array RuleBuilt.ByteCase

/-- The elements that `e` adds to the list `l`, one or more. -/
partial def added? (l e : Expr) : Option (Array Expr) := do
  let (``HAppend.hAppend, #[_, _, _, _, l', ys]) := e.getAppFnArgs | none
  let (_, ys) ← ys.listLit?
  if ys.isEmpty then none
  if l' == l then return ys.toArray
  return (← added? l l') ++ ys

/-- What may be true of every element `x` that a loop appends, if the code
around `append` says nothing about it. -/
def elementGuesses (l : Loop) (x : Expr) : MetaM (Array Expr) := do
  let zero := toExpr (0 : Int)
  let some n ← size? x | return #[]
  unless (← whnfR (← inferType n)).isConstOf ``Int do return #[]
  let mut out := #[← mkAppM ``LT.lt #[zero, n]]
  if n == x then out := out.push (← mkAppM ``LE.le #[zero, n])
  else for m in ← sizes l.inputs do
    if (← inferType m).isConstOf ``Int then out := out.push (← mkAppM ``LE.le #[n, m])
  return out

/-- The lists that a loop builds, as in a function that keeps or converts the
elements of its argument. -/
def At.growths (a : At) : TacticM (Array Growth) := do
  let next := a.next
  let fixed := (a.states.zipIdx.filter fun (_, i) => next.all fun p => (a.after p)[i]! == a.states[i]!).map fun (s, i) => (s, a.init[i]!)
  let mut out := #[]
  for i in [0:a.states.size] do
    let (now, first) := (← leaves a.states[i]!, ← leaves a.init[i]!)
    let after ← next.mapM fun p => leaves (a.after p)[i]!
    for k in [0:now.size] do
      let (l, l₀) := (now[k]!, first[k]!)
      unless after.any (fun xs => (added? l xs[k]!).isSome) && after.all (fun xs => xs[k]! == l || (added? l xs[k]!).isSome) do continue
      let (``List, #[α]) := (← whnfR (← inferType l)).getAppFnArgs | continue
      let some d ← zero? α | continue
      -- If every pass appends one element, its place follows from the loop's index.
      let mut link? := none
      if after.all fun xs => ((added? l xs[k]!).getD #[]).size == 1 then
        for (v, v₀) in a.states.zip a.init do
          unless ← isDefEq (← inferType v) (mkConst ``Int) do continue
          let some start := v₀.int? | continue
          let up ← next.allM fun p => do
            return (← follow false a.states (a.facts ++ (← a.along p)) #[← mkEq (v.replaceFVars a.states (a.after p)) (← mkAppM ``HAdd.hAdd #[v, toExpr (1 : Int)])])[0]!
          if up && (← startsEmpty l₀) then
            link? := some (← mkEq (← lengthOf l) (← mkAppM ``HAdd.hAdd #[v, toExpr (-start)]))
            break
      let link := link?.getD (mkConst ``True)
      -- The indexes that are the place of the new element.
      let mut places := #[]
      if link?.isSome then
        for e in (next.zip after).flatMap fun (p, xs) => p.conds ++ (added? l xs[k]!).getD #[] do
          for t in elementsIn e do
            if places.contains t || !a.states.any (t.containsFVar ·.fvarId!) then continue
            let same ← mkEq t (← mkAppM ``List.length #[l])
            let ok ← next.allM fun p => do return (← follow false a.states (a.facts ++ #[link] ++ (← a.along p)) #[same])[0]!
            if ok then places := places.push t
      -- What each path that appends says about the new element. The loop can also
      -- append something at its end.
      let last := a.done.flatMap fun p => (p.outcome.getAppArgs.filterMap (added? l)).map (p, ·)
      let adds := ((next.zip after).filterMap fun (p, xs) => return (p, ← added? l xs[k]!)) ++ last
      let bytes ← adds.flatMapM fun (p, ys) => ys.filterMapM fun y => (RuleBuilt.byteCase? p.conds a.states y : MetaM _)
      let Q? ← withLocalDeclsDND #[(`j, mkConst ``Nat), (`x, α)] fun ys => do
        let #[j, x] := ys | throwError "no variables"
        let mut cases := #[]
        for (p, y) in adds.flatMap fun (p, ys) => ys.map (p, ·) do
          let general (e : Expr) : Option Expr :=
            let e := (places.foldl (fun e t => put e t j) e).replaceFVars (fixed.map (·.1)) (fixed.map (·.2))
            if a.states.any (e.containsFVar ·.fvarId!) then none else some e
          let mut facts := (p.conds.filterMap fun c => general (put c y x)).filter (·.containsFVar x.fvarId!)
          for (part, z) in (← leaves x).zip (← leaves y) do
            if let some z := general z then facts := facts.push (← mkEq part z)
          if let some b := bytes.find? (fun b => b.value == y && b.conds.all p.conds.contains) then facts := facts.push (b.says.beta #[x])
          let fact := if facts.isEmpty then mkConst ``True else conj facts
          unless cases.contains fact do cases := cases.push fact
        let always (guesses : Array Expr) : TacticM (Array Expr) := do
          let mut left := guesses
          for (p, ys) in adds do
            for y in ys do
              left := keep left (← follow false a.states (a.facts ++ p.conds) (left.map (·.replaceFVar x y)))
          return left
        unless cases.contains (mkConst ``True) do
          let says := cases.pop.foldr mkOr cases.back!
          -- A tokenizer looks up the text that it adds, and adds no empty one.
          let long ← if α.isAppOfArity ``List 1 then always #[← mkAppM ``LT.lt #[toExpr (0 : Int), ← lengthOf x]] else pure #[]
          return some (← mkLambdaFVars ys (conj (long.push says)))
        let left ← always (← elementGuesses a.ran.loop x)
        if left.isEmpty then return none
        return some (← mkLambdaFVars ys (conj left))
      if let some Q := Q? then out := out.push ⟨i, k, α, l, l₀, d, Q, link, places, bytes⟩
  return out

/-- What is true before each pass if the list is `l`. -/
def Growth.grew (g : Growth) (l : Expr) : MetaM Expr := do
  return mkAnd (mkAppN (mkConst ``Grew) #[g.type, ← mkAppM ``List.length #[g.first], l, g.zero, g.Q]) g.link

/-- What this says about each element of the list `l`. -/
def Growth.says (g : Growth) (l : Expr) : MetaM Expr := do
  let start ← if ← startsEmpty g.first then pure (toExpr (0 : Int)) else lengthOf g.first
  let each ← withLocalDeclD `j (mkConst ``Nat) fun j => do
    mkLambdaFVars #[j] (← openFields (g.Q.beta #[j, ← mkAppM ``Option.getD #[← getAt l j, g.zero]]))
  return mkApp3 (mkConst ``Each) start (← lengthOf l) each

/-- Prove `Grew` for the list `new`, which is the one of `g` with more elements,
from the proof `h` of `Grew` for that one. -/
partial def Growth.adds (g : Growth) (h new : Expr) : TacticM Expr := do
  if new == g.list then return h
  let (``HAppend.hAppend, #[_, _, _, _, l, ys]) := new.getAppFnArgs | throwError "another list"
  let some (_, ys) := ys.listLit? | throwError "unknown elements"
  let mut h ← g.adds h l
  let mut before := #[]
  let old ← mkAppM ``List.length #[l]
  for y in ys do
    let size ← if before.isEmpty then pure old else mkAppM ``HAdd.hAdd #[old, toExpr before.size]
    let (goal, goal') := (g.Q.beta #[size, y], ← openFields (g.Q.beta #[size, y]))
    let mut same ← (g.places.filter fun t => (goal'.find? (· == t)).isSome).mapM fun t => do settleFact (← mkEq t size)
    let equal := same.size
    for b in g.bytes do
      if b.value == y then if let some hs := (← b.conds.mapM (hypothesis? ·)).mapM id then
        same := same.push (mkAppN b.proof (#[b.byte] ++ hs.map mkFVar))
    let known ← same.mapM fun h => do instantiateMVars (← inferType h)
    let known := known.zipIdx.map fun (t, i) => if i < equal then t else t.headBeta
    let q ← proveBy (← known.foldrM (mkArrow · ·) goal') (if equal == 0
      then `(tactic| (intros; forget_runs; first | stored | (loop_facts <;> first | stored | loop_close)))
      else `(tactic| (repeat (intro same; try use_equation same)) <;> (forget_runs; first | stored | (loop_facts <;> first | stored | loop_close))))
    let q ← mkExpectedTypeHint (mkAppN q same) goal
    h ← if before.isEmpty then mkAppM ``Grew.next #[h, q] else mkAppM ``Grew.push #[h, q]
    before := before.push y
  mkExpectedTypeHint h (mkAppN (mkConst ``Grew) #[g.type, ← mkAppM ``List.length #[g.first], new, g.zero, g.Q])

/-- Prove `grew` after a pass that goes on with the loop variables `args`, from
the proof `h` of what it says before that. -/
def At.keepsGrowth (a : At) (g : Growth) (h : Expr) (args : Array Expr) : TacticM Expr := do
  let linked ← settleFact (g.link.replaceFVars a.states args)
  mkAppM ``And.intro #[← g.adds (← mkAppM ``And.left #[h]) (← leaves args[g.state]!)[g.leaf]!, linked]

/-- The proof of `grew` before the first pass. -/
def At.startsGrowth (a : At) (g : Growth) : TacticM Expr := outside a.states do
  mkAppM ``And.intro #[← mkAppM ``Grew.start #[g.first, g.zero, g.Q], ← settleFact (g.link.replaceFVars a.states a.init)]

/-- What the loop says about each element of the result `final`, which is number
`place` of the results and their fields, with a proof. -/
def At.grown (a : At) (g : Growth) (final : Expr) (place : Nat) : TacticM (Option (Expr × Expr)) := do
  let r := a.ran
  limited 100000 (otherwise := none) do
    let G ← g.says final
    let motive ← withLocalDeclD `l (← inferType g.list) fun l => do mkLambdaFVars #[l] (← g.says l)
    let grew ← g.grew g.list
    let I ← forStates r.S a.states grew
    let part ← withLocalDeclD `x r.R fun x => do
      mkLambdaFVars #[x] (← (← fields r.results.size x).flatMapM (leaves ·))[place]!
    let body ← withFacts a.known fun _ => withFacts grew fun h =>
      onPaths (fun e => do return mkAppN (mkConst ``Keeps) #[r.S, r.R, r.C, ← tuple r.results, I, G, r.view.beta #[e]])
        (fun x => do
          let args ← outcomeArgs x
          if isOutcome x "next" then withFacts (a.known args) fun _ => a.keepsGrowth g h args
          else if isOutcome x "done" then withFacts (← mkEq (← tuple args) (← tuple r.results)) fun same => do
            let value := (← args.flatMapM (leaves ·))[place]!
            let same ← mkExpectedTypeHint (← mkCongrArg part same) (← mkEq value final)
            let grew ← g.adds (← mkAppM ``And.left #[h]) value
            mkEqMP (← mkCongrArg motive same) (← mkExpectedTypeHint (← mkAppM ``And.right #[grew]) (motive.beta #[value]))
          else return mkConst ``True.intro) (r.loop.step.beta a.states)
    let pass ← onTuple r.S a.states.size (← mkLambdaFVars a.states body)
    return some (G, mkAppN (mkConst ``alone) #[r.S, r.R, r.M, r.C, ← tuple a.init, ← tuple r.results, I, G, pass, r.proof, ← a.startsGrowth g])

/-- What is known about the lists that the loop builds and returns, with proofs,
and the other lists that it builds. -/
def At.allGrown (a : At) : TacticM (Array (Expr × Expr) × Array Growth) := do
  let results ← a.ran.results.flatMapM (leaves ·)
  let mut (out, rest) := (#[], #[])
  for g in ← a.growths do
    let mut returned := false
    for (final, place) in results.zipIdx do
      unless ← isDefEq (← inferType final) (← inferType g.list) do continue
      let values ← a.done.mapM fun p => p.outcome.getAppArgs.flatMapM (leaves ·)
      unless values.all fun xs => xs[place]! == g.list || (added? g.list xs[place]!).isSome do continue
      if let some fact ← a.grown g final place then
        out := out.push fact
        returned := true
    unless returned do rest := rest.push g
  return (out, rest)

/-! ### Texts that a loop builds -/
section
open RuleBuilt

/-- A text in the loop variables that passes make longer at its end: `list` was
`first`, and `next` are the pieces that each path adds. If the loop returns it
with the pieces `done`, it becomes the text `final`, which is number `place` of
the results. -/
structure Built where
  type : Expr
  list : Expr
  first : Expr
  next : Array (Array Expr)
  final? : Option (Expr × Nat) := none
  done : Array (Array Expr) := #[]

def At.built (a : At) : TacticM (Array Built) := do
  let results ← a.ran.results.flatMapM (leaves ·)
  let next ← a.next.mapM fun p => (a.after p).flatMapM (leaves ·)
  let done ← a.done.mapM fun p => p.outcome.getAppArgs.flatMapM (leaves ·)
  let mut out := #[]
  for (l, l₀, i) in (← a.states.flatMapM (leaves ·)).zip ((← a.init.flatMapM (leaves ·)).zipIdx) do
    let (``List, #[type]) := (← whnfR (← inferType l)).getAppFnArgs | continue
    let some next := next.mapM fun xs => (xs[i]?).bind (addedPieces? l) | continue
    if next.all (·.isEmpty) then continue
    let mut returned := false
    for (final, place) in results.zipIdx do
      let some done := done.mapM fun xs => (xs[place]?).bind (addedPieces? l) | continue
      out := out.push ⟨type, l, l₀, next, some (final, place), done⟩
      returned := true
    unless returned do out := out.push { type, list := l, first := l₀, next }
  return out

/-- Something that is true before each pass: `I` for the loop variables with the
given values. The proof `next` for the end of a pass gets the number of the path,
the loop variables after it, and the proof of `I` before it. From `I` follows
`G` for the text that the loop returns, which `done` proves in the same way. -/
structure Kept where
  I : Array Expr → MetaM Expr
  start : TacticM Expr
  next : Nat → Array Expr → Expr → TacticM Expr
  G : Expr → MetaM Expr
  done : Nat → Expr → Expr → TacticM Expr

/-- The number of the path that the conditions in the context and the outcome are from. -/
def pathNumber? (ps : Array Path) (x : Expr) : TacticM (Option Nat) := do
  for (p, i) in ps.zipIdx do
    if p.outcome == x then if ← p.conds.allM fun c => return (← hypothesis? c).isSome then return some i
  return none

/-- Prove `Keeps C r I goal` for the passes, where `done` proves `goal` at an end. -/
def At.keepsAll (a : At) (k : Kept) (goal : Expr) (done : Expr → Expr → TacticM Expr) : TacticM (Expr × Expr) := do
  let r := a.ran
  let now ← k.I a.states
  let IT ← forStates r.S a.states now
  let body ← withFacts a.known fun _ => withFacts now fun h =>
    onPaths (fun e => do return mkAppN (mkConst ``Keeps) #[r.S, r.R, r.C, ← tuple r.results, IT, goal, r.view.beta #[e]])
      (fun x => do
        let args ← outcomeArgs x
        if isOutcome x "next" then withFacts (a.known args) fun _ => do
          let some i ← pathNumber? a.next x | mkFalseElim (← k.I args) (← settleFact (mkConst ``False))
          k.next i args h
        else if isOutcome x "done" then done x h
        else return mkConst ``True.intro) (r.loop.step.beta a.states)
  return (IT, body)

/-- What `k` says about the text that the loop returns, with a proof. -/
def At.atEnd (a : At) (k : Kept) (final : Expr) (place : Nat) : TacticM (Expr × Expr) := do
  let r := a.ran
  let goal ← k.G final
  let motive ← withLocalDeclD `l (← inferType final) fun l => do mkLambdaFVars #[l] (← k.G l)
  let part ← withLocalDeclD `x r.R fun x => do
    mkLambdaFVars #[x] (← (← fields r.results.size x).flatMapM (leaves ·))[place]!
  let (I, body) ← a.keepsAll k goal fun x h => do
    let args ← outcomeArgs x
    withFacts (← mkEq (← tuple args) (← tuple r.results)) fun same => do
      let value := (← args.flatMapM (leaves ·))[place]!
      let some i ← pathNumber? a.done x | mkFalseElim goal (← settleFact (mkConst ``False))
      let same ← mkExpectedTypeHint (← mkCongrArg part same) (← mkEq value final)
      mkEqMP (← mkCongrArg motive same) (← mkExpectedTypeHint (← k.done i value h) (motive.beta #[value]))
  let pass ← onTuple r.S a.states.size (← mkLambdaFVars a.states body)
  return (goal, mkAppN (mkConst ``alone) #[r.S, r.R, r.M, r.C, ← tuple a.init, ← tuple r.results, I, goal, pass, r.proof, ← outside a.states k.start])

/-- Add `k` to the facts that hold before every pass. If `edge`, only `edge_rule` can use it. -/
def Ran.withKept (r : Ran) (a : At) (k : Kept) (edge : Bool) : TacticM Ran := do
  let goal := mkConst ``True
  let (I, body) ← a.keepsAll k goal fun x _ => do
    withFacts (← mkEq (← tuple (← outcomeArgs x)) (← tuple r.results)) fun _ => return mkConst ``True.intro
  let body ← lambdaTelescope body fun hs e => do mkLambdaFVars hs (← mkAppM ``Keeps.next #[e])
  let now ← k.I a.states
  let says := if edge then mkApp (mkConst ``Edge) now else now
  let P ← forStates r.S a.states says
  let pass ← onTuple r.S a.states.size (← mkLambdaFVars a.states body)
  let same ← onTuple r.S a.states.size (← mkLambdaFVars a.states (← withFacts now fun h => return h))
  let proof := mkAppN (mkConst ``kept) #[r.S, r.R, r.M, r.C, ← tuple a.init, ← tuple r.results, I, P, pass, same, r.proof, ← outside a.states k.start]
  let C ← withLocalDeclD `x r.S fun x => mkLambdaFVars #[x] (mkAnd (r.C.beta #[x]) (P.beta #[x]))
  return { r with C, proof, stored := r.stored.push (← mkLambdaFVars a.states says), built := true }

/-- A proof of the disjunction of `props` from the one of number `i`. -/
def orAt (props : Array Expr) (i : Nat) (proof : Expr) : MetaM Expr := do
  let all := (props.pop.zipIdx).foldr (fun (p, j) rest => (p, j) :: rest) []
  let rec go : List (Expr × Nat) → MetaM Expr
    | [] => return proof
    | (p, j) :: rest => do
      let others := (rest.map (·.1)).foldr mkOr props.back!
      if j == i then return mkApp3 (mkConst ``Or.inl) p others proof
      return mkApp3 (mkConst ``Or.inr) p others (← go rest)
  go all

def anyOf (props : Array Expr) : Expr := props.pop.foldr mkOr props.back!

/-- A statement about the text `l` as a function of the loop variables, but not of
those in `l`. -/
def At.about (a : At) (l : Expr) (says : Expr → MetaM Expr) : MetaM Expr := do
  withLocalDeclD `l (← inferType l) fun z => do
    return (← mkLambdaFVars #[z] (← mkLambdaFVars a.states (← says z))).beta #[l]

/-- What is true of the text `l` at each end of the loop if there was no pass, as
functions of the first values of the loop variables. -/
def At.atOnce (a : At) (b : Built) (l : Expr) : MetaM (Array Expr) := do
  (a.done.zip b.done).mapM fun (p, pieces) => a.about l fun l => do
    let conds := p.conds.filter fun c => a.states.any (c.containsFVar ·.fvarId!)
    return (conj (#[← mkEq l (← RuleBuilt.join b.type (#[b.list] ++ pieces))] ++ conds))

/-- From `h`, a proof of `P` for the loop variables, the same for their first
values, if `same` says that they still have these. -/
def At.beforePasses (a : At) (P same h : Expr) : TacticM Expr := do
  let motive ← onTuple a.ran.S a.states.size P
  mkExpectedTypeHint (← mkEqMP (← mkCongrArg motive same) (← mkExpectedTypeHint h (motive.beta #[← tuple a.states]))) (P.beta a.init)

/-- A proof that `value` is `l` and more `pieces`. -/
def addsPieces (type l : Expr) (pieces : Array Expr) (value : Expr) : TacticM Expr := do
  proveBy (← mkEq value (← RuleBuilt.join type (#[l] ++ pieces))) `(tactic| first | rfl | (flat_text; done))

/-- Prove `atOnce` at the end number `i`, if there was no pass. -/
def At.endsAtOnce (a : At) (b : Built) (i : Nat) (value same : Expr) : TacticM Expr := do
  let P := (← a.atOnce b value)[i]!
  let (type, equal) := (P.beta a.states, ← addsPieces b.type b.list b.done[i]! value)
  let all ← proveBy (← mkArrow (← inferType equal) type) `(tactic| (intro equal; (repeat' apply And.intro) <;> known))
  a.beforePasses P same (mkApp all equal)

/-- Prove `goal` in both cases of `h`. -/
def orElim (h goal : Expr) (left right : Expr → TacticM Expr) : TacticM Expr := do
  let (``Or, #[a, b]) := (← instantiateMVars (← inferType h)).getAppFnArgs | throwError "no cases"
  return mkAppN (mkConst ``Or.elim) #[a, b, goal, h, ← withFacts a left, ← withFacts b right]

/-- A proof that `value`, which is `l` and more `pieces`, starts with what `h` says about `l`. -/
def startsMore (type l : Expr) (pieces : Array Expr) (value h : Expr) : TacticM Expr := do
  let c ← RuleBuilt.join type pieces
  mkAppM ``Starts.more #[c, h, ← proveBy (← mkEq value (← mkAppM ``HAppend.hAppend #[l, c])) `(tactic| first | rfl | (flat_text; done))]

/-- A proof that `value`, which is `l` and more `pieces`, ends with the last `n` of them. -/
def finishesWith (type l : Expr) (pieces : Array Expr) (n : Nat) (value : Expr) : TacticM Expr := do
  let last ← RuleBuilt.join type (pieces[pieces.size - n:].toArray)
  let rest ← RuleBuilt.join type (#[l] ++ pieces[:pieces.size - n].toArray)
  let same ← proveBy (← mkEq value (← mkAppM ``HAppend.hAppend #[rest, last])) `(tactic| first | rfl | (flat_text; done))
  mkExpectedTypeHint (← mkAppOptM ``Exists.intro #[none, ← withLocalDeclD `t (← inferType l) fun t => do
    mkLambdaFVars #[t] (← mkEq value (← mkAppM ``HAppend.hAppend #[t, last])), rest, same]) (← mkAppM ``Finishes #[last, value])

/-- The text starts with what it was before the loop. -/
def At.keepsStart (a : At) (b : Built) : TacticM Kept := do
  let starts (l : Expr) : MetaM Expr := mkAppM ``Starts #[b.first, l]
  let list (values : Array Expr) := openFields (b.list.replaceFVars a.states values)
  return {
    I := fun values => do starts (← list values)
    start := do mkAppM ``Starts.same #[← mkEqRefl b.first]
    next := fun i values h => do startsMore b.type b.list b.next[i]! (← list values) h
    G := fun l => do return mkApp (mkConst ``Edge) (← starts l)
    done := fun i value h => do startsMore b.type b.list b.done[i]! value h }

/-- If there was a pass, the text starts with what the first one added. -/
def At.firstPiece (a : At) (b : Built) : TacticM (Option Kept) := do
  if b.next.any (·.isEmpty) then return none
  let mut possible := #[]
  let mut pieces := #[]
  for (p, new) in a.next.zip b.next do
    let conds := p.conds.map (·.replaceFVars a.states a.init)
    let ok := !(← follow false #[] conds #[mkConst ``False])[0]!
    possible := possible.push ok
    let new := new.map (·.replaceFVars a.states a.init)
    if ok && !pieces.contains new then pieces := pieces.push new
  let #[new] := pieces | return none
  let start ← RuleBuilt.join b.type (#[b.first] ++ new)
  let first ← tuple a.init
  let list (values : Array Expr) := openFields (b.list.replaceFVars a.states values)
  let starts (l : Expr) : MetaM Expr := mkAppM ``Starts #[start, l]
  let I (values : Array Expr) : MetaM Expr := do return mkOr (← mkEq (← tuple values) first) (← starts (← list values))
  let props (l : Expr) : MetaM (Array Expr) := do return ((← a.atOnce b l).map (·.beta a.init)).push (← starts l)
  return some {
    I
    start := do mkAppOptM ``Or.inl #[none, ← starts b.first, ← mkEqRefl first]
    next := fun i values h => do
      let value ← list values
      let other ← mkEq (← tuple values) first
      orElim h (← I values)
        (fun same => do
          let proof ← if possible[i]! then do
              let P ← a.about value fun l => do mkEq l (← RuleBuilt.join b.type (#[b.list] ++ b.next[i]!))
              mkAppM ``Starts.same #[← mkExpectedTypeHint (← a.beforePasses P same (← addsPieces b.type b.list b.next[i]! value)) (← mkEq value start)]
            else mkFalseElim (← starts value) (← settleFact (mkConst ``False))
          mkAppOptM ``Or.inr #[other, none, proof])
        (fun h => do mkAppOptM ``Or.inr #[other, none, ← startsMore b.type b.list b.next[i]! value h])
    G := fun l => do return mkApp (mkConst ``Edge) (anyOf (← props l))
    done := fun i value h => do
      let props ← props value
      orElim h (anyOf props)
        (fun same => do orAt props i (← a.endsAtOnce b i value same))
        (fun h => do orAt props (props.size - 1) (← startsMore b.type b.list b.done[i]! value h)) }

/-- If there was a pass, the text ends with what one of the passes added, or with
what the loop added when it ended. -/
def At.lastPiece (a : At) (b : Built) : TacticM (Option Kept) := do
  let changes (e : Expr) := a.states.any (e.containsFVar ·.fvarId!)
  let tail (pieces : Array Expr) : Nat := (pieces.reverse.takeWhile (!changes ·)).size
  let ending (pieces : Array Expr) : MetaM Expr := RuleBuilt.join b.type pieces[pieces.size - tail pieces:].toArray
  let none? (pieces : Array Expr) := !pieces.isEmpty && tail pieces == 0
  if b.done.any none? then return none
  let after := b.done.any (·.isEmpty) || b.final?.isNone
  if after && b.next.any none? then return none
  let passes ← (if after then b.next.filter (!·.isEmpty) else #[]).mapM (ending ·)
  let ends := dedupe (passes ++ (← (b.done.filter (!·.isEmpty)).mapM (ending ·)))
  let first ← tuple a.init
  let always := b.next.all (!·.isEmpty)
  let list (values : Array Expr) := openFields (b.list.replaceFVars a.states values)
  let finishes (l : Expr) : MetaM (Array Expr) := ends.mapM fun p => mkAppM ``Finishes #[p, l]
  let before (values : Array Expr) : MetaM Expr := do
    if !after then return mkConst ``True
    if always then mkEq (← tuple values) first else mkEq (← list values) b.first
  let I (values : Array Expr) : MetaM Expr := do return mkOr (← before values) (anyOf (← finishes (← list values)))
  -- What is true if no pass added something.
  let nothing (l : Expr) : MetaM (Array Expr) := do
    if !after then return #[]
    if always then return (← a.atOnce b l).map (·.beta a.init) else return #[← mkEq l b.first]
  let props (l : Expr) : MetaM (Array Expr) := do return (← nothing l) ++ (← finishes l)
  let adds (value : Expr) (pieces : Array Expr) : TacticM Expr := do
    let some j := ends.idxOf? (← ending pieces) | throwError "no such end"
    orAt (← finishes value) j (← finishesWith b.type b.list pieces (tail pieces) value)
  -- Put a proof of one of `finishes` after the other cases.
  let behind (value proof : Expr) : TacticM Expr := do
    return (← nothing value).foldr (init := (proof, anyOf (← finishes value))) (fun p (h, t) => (mkApp3 (mkConst ``Or.inr) p t h, mkOr p t)) |>.1
  return some {
    I
    start := do mkAppOptM ``Or.inl #[none, anyOf (← finishes b.first), ← if !after then pure (mkConst ``True.intro) else if always then mkEqRefl first else mkEqRefl b.first]
    next := fun i values h => do
      if !after then return ← mkAppOptM ``Or.inl #[none, anyOf (← finishes (← list values)), mkConst ``True.intro]
      if b.next[i]!.isEmpty then return h
      mkAppOptM ``Or.inr #[← before values, none, ← adds (← list values) b.next[i]!]
    G := fun l => do return mkApp (mkConst ``Edge) (anyOf (← props l))
    done := fun i value h => do
      if !b.done[i]!.isEmpty then return ← behind value (← adds value b.done[i]!)
      let props ← props value
      orElim h (anyOf props)
        (fun same => do orAt props (if always then i else 0) (← if always then a.endsAtOnce b i value same else pure same))
        (fun h => behind value h) }

/-- The length of a text that gets the same number of bytes in every pass. -/
def At.builtSize (a : At) (b : Built) : TacticM (Option Kept) := do
  let zero := toExpr (0 : Int)
  let same (all : Array (Array Expr)) : MetaM (Option Expr) := do
    let sizes ← all.mapM (RuleBuilt.joinedSize ·)
    let some size := sizes[0]? | return none
    if sizes.any (· != size) || a.states.any (size.containsFVar ·.fvarId!) then return none
    return some size
  let some C ← same b.next | return none
  let some D ← (if b.final?.isNone then return some zero else same b.done) | return none
  let start ← RuleBuilt.joinedSize (RuleBuilt.joined b.first)
  let plus (x y : Expr) : MetaM Expr := if x == zero then pure y else if y == zero then pure x else mkAppM ``HAdd.hAdd #[x, y]
  for (v, v₀) in a.states.zip a.init do
    unless ← isDefEq (← inferType v) (mkConst ``Int) do continue
    let some first := v₀.int? | continue
    let count (v : Expr) : MetaM Expr := if first == 0 then pure v else mkAppM ``HSub.hSub #[v, v₀]
    let after (p : Path) := v.replaceFVars a.states (a.after p)
    let one := toExpr (1 : Int)
    let up ← a.next.allM fun p => do
      return (← follow false a.states (a.facts ++ (← a.along p)) #[← mkEq (after p) (← mkAppM ``HAdd.hAdd #[v, one])])[0]!
    unless up do continue
    let mut ends := #[]
    for e in ← sizes a.ran.loop.inputs do
      unless (← inferType e).isConstOf ``Int do continue
      ends := ends.push e
      if first > 0 then ends := ends.push (← mkAppM ``HSub.hSub #[e, v₀])
    let k ← count v
    for E in ends do
      let guesses := #[← mkAppM ``LE.le #[zero, k], mkOr (← mkAppM ``LE.le #[k, E]) (← mkEq k zero)]
      let known ← a.keeps false guesses #[] #[(#[], a.init)]
      let there := mkOr (← mkEq k E) (mkAnd (← mkEq k zero) (← mkAppM ``LE.le #[E, zero]))
      let reached ← a.done.allM fun p => do return (← follow false a.states (a.facts ++ known ++ (← a.along p)) #[there])[0]!
      unless reached do continue
      let list (values : Array Expr) := openFields (b.list.replaceFVars a.states values)
      let size (l k : Expr) : MetaM Expr := do mkEq (← lengthOf l) (← mkAppM ``HAdd.hAdd #[start, ← mkAppM ``HMul.hMul #[C, k]])
      let also (values : Array Expr) := conj (known.map (·.replaceFVars a.states values))
      let I (values : Array Expr) : MetaM Expr := do return mkAnd (also values) (← size (← list values) (← count (v.replaceFVars a.states values)))
      let longer (value more : Expr) : TacticM Expr := do
        proveBy (← mkEq (← lengthOf value) (← mkAppM ``HAdd.hAdd #[← lengthOf b.list, more])) `(tactic| ((try simp only [List.length_append, List.length_cons, List.length_nil]); omega))
      let G (l : Expr) : MetaM Expr := do
        let n ← lengthOf l
        return mkOr (← mkEq n (← plus (← plus start (← mkAppM ``HMul.hMul #[C, E])) D)) (mkAnd (← mkEq n (← plus start D)) (← mkAppM ``LE.le #[E, zero]))
      return some {
        I
        start := do mkAppM ``And.intro #[← settleFact (also a.init), ← proveBy (← size b.first (← count v₀))
          `(tactic| ((try simp only [List.length_append, List.length_cons, List.length_nil, Int.sub_self, Int.mul_zero]); omega))]
        next := fun _ values h => do
          let next ← count (v.replaceFVars a.states values)
          mkAppM ``And.intro #[← settleFact (also values), ← mkAppM ``RuleBuilt.longer #[← mkAppM ``And.right #[h], ← longer (← list values) C,
            ← settleFact (← mkEq next (← mkAppM ``HAdd.hAdd #[k, one]))]]
        G
        done := fun _ value h => do
          let whole ← mkAppM ``longer_end #[← mkAppM ``And.right #[h], ← longer value D, ← settleFact there]
          return mkApp (← proveBy (← mkArrow (← inferType whole) (← G value)) `(tactic| (intro whole; omega))) whole }
  return none

/-- What is known about the texts that the loop builds, with proofs. Those that it
does not return change the run. -/
def At.allBuilt (a : At) : TacticM (Ran × Array (Expr × Expr)) := do
  let mut (r, out) := (a.ran, #[])
  for b in ← a.built do
    let bytes ← isDefEq b.type (mkApp (mkConst ``BitVec) (toExpr 8))
    let mut parts : Array (Bool × TacticM (Option Kept)) := #[]
    if bytes then
      unless ← startsEmpty b.first do parts := parts.push (true, some <$> a.keepsStart b)
      parts := parts ++ #[(true, a.firstPiece b), (true, a.lastPiece b)]
    if bytes || b.next.any (·.size > 1) then parts := parts.push (false, a.builtSize b)
    for (edge, part) in parts do
      let now := r
      let result? ← limited 100000 (otherwise := none) do
        let some k ← part | return none
        if let some (final, place) := b.final? then return some (now, #[← a.atEnd k final place])
        return some (← now.withKept { a with ran := now } k edge, #[])
      if let some (r', facts) := result? then
        r := r'
        out := out ++ facts
  return (r, out)

/-- Prove `goal`, which is about a text that the loop does not return, from what is
known when the loop ends. -/
def fromBuilt (r : Ran) (goal : Expr) : TacticM Expr := r.withPass fun a => do
  let r := a.ran
  let true_ := mkConst ``True
  let I ← forStates r.S a.states true_
  let body ← withFacts a.known fun _ => withFacts true_ fun _ =>
    onPaths (fun e => do return mkAppN (mkConst ``Keeps) #[r.S, r.R, r.C, ← tuple r.results, I, goal, r.view.beta #[e]])
      (fun e => do
        let args ← outcomeArgs e
        if isOutcome e "next" then withFacts (a.known args) fun _ => return mkConst ``True.intro
        else if isOutcome e "done" then withFacts (← mkEq (← tuple args) (← tuple r.results)) fun same => do
          let motive ← onTuple r.R r.results.size (← mkLambdaFVars r.results goal)
          let now ← instantiateMVars (motive.beta #[← tuple args])
          let goal' ← substitute goal r.results args
          let proof ← proveBy goal' `(tactic| first | (keep_edges; edge_rule) | (forget_runs; (try equal_products); loop_facts <;> loop_close))
          let proof ← mkExpectedTypeHint (mkApp (← proveBy (← mkArrow goal' now) `(tactic| (intro h; first | exact h | simp_all))) proof) now
          mkExpectedTypeHint (← mkEqMP (← mkCongrArg motive same) proof) goal
        else return mkConst ``True.intro) (r.loop.step.beta a.states)
  let pass ← onTuple r.S a.states.size (← mkLambdaFVars a.states body)
  return mkAppN (mkConst ``alone) #[r.S, r.R, r.M, r.C, ← tuple a.init, ← tuple r.results, I, goal, pass, r.proof, mkConst ``True.intro]
end

/-- Add what is known about a list that the loop builds to the facts that hold
before every pass. -/
def Ran.withGrowth (r : Ran) (a : At) (g : Growth) : TacticM Ran := do
  let (grew, G, result) := (← g.grew g.list, mkConst ``True, ← tuple r.results)
  let says := mkAnd (← g.says g.list) g.link
  let (I, P) := (← forStates r.S a.states grew, ← forStates r.S a.states says)
  let body ← withFacts a.known fun _ => withFacts grew fun h => do
    let proof ← onPaths (fun e => do return mkAppN (mkConst ``Keeps) #[r.S, r.R, r.C, result, I, G, r.view.beta #[e]])
      (fun x => do
        let args ← outcomeArgs x
        if isOutcome x "next" then withFacts (a.known args) fun _ => a.keepsGrowth g h args
        else if isOutcome x "done" then withFacts (← mkEq (← tuple args) result) fun _ => return mkConst ``True.intro
        else return mkConst ``True.intro) (r.loop.step.beta a.states)
    mkAppM ``Keeps.next #[proof]
  let pass ← onTuple r.S a.states.size (← mkLambdaFVars a.states body)
  let parts ← withFacts grew fun h => do
    mkExpectedTypeHint (← mkAppM ``And.intro #[← mkAppM ``And.right #[← mkAppM ``And.left #[h]], ← mkAppM ``And.right #[h]]) says
  let parts ← onTuple r.S a.states.size (← mkLambdaFVars a.states parts)
  let proof := mkAppN (mkConst ``kept) #[r.S, r.R, r.M, r.C, ← tuple a.init, result, I, P, pass, parts, r.proof, ← a.startsGrowth g]
  let C ← withLocalDeclD `x r.S fun x => mkLambdaFVars #[x] (mkAnd (r.C.beta #[x]) (P.beta #[x]))
  return { r with C, proof, stored := #[← mkLambdaFVars a.states says] }

/-- What the loop stored in lists that it returns, with proofs, and the other
lists that it changes. -/
def At.allWritten (a : At) : TacticM (Array (Expr × Expr) × Array Store) := do
  let results ← a.ran.results.flatMapM (leaves ·)
  let mut (out, rest) := (#[], #[])
  for s in ← a.stores do
    let mut returned := false
    for (final, place) in results.zipIdx do
      unless ← isDefEq (← inferType final) (← inferType s.list) do continue
      let values ← a.done.mapM fun p => p.outcome.getAppArgs.flatMapM (leaves ·)
      unless values.all (·[place]! == s.list) do continue
      if let some fact ← a.written s final place results then
        out := out.push fact
        returned := true
    unless returned do rest := rest.push s
  return (out, rest)

/-- Add what the passes stored in a list to the facts that hold before every pass. -/
def Ran.withStore (r : Ran) (a : At) (s : Store) : TacticM Ran := do
  let (wrote, G) := (s.wrote s.index s.list, mkConst ``True)
  let (I, says) := (← forStates r.S a.states wrote, ← s.says s.index s.list)
  let P ← forStates r.S a.states says
  let result ← tuple r.results
  let body ← withFacts a.known fun _ => withFacts wrote fun h => do
    let proof ← onPaths (fun e => do return mkAppN (mkConst ``Keeps) #[r.S, r.R, r.C, result, I, G, r.view.beta #[e]])
      (fun x => do
        let args ← outcomeArgs x
        if isOutcome x "next" then withFacts (a.known args) fun _ => a.keepsStore s h args
        else if isOutcome x "done" then withFacts (← mkEq (← tuple args) result) fun _ => return mkConst ``True.intro
        else return mkConst ``True.intro) (r.loop.step.beta a.states)
    mkAppM ``Keeps.next #[proof]
  let pass ← onTuple r.S a.states.size (← mkLambdaFVars a.states body)
  let same ← mkAppM ``Int.le_refl #[s.index]
  let parts ← withFacts wrote fun h => do
    mkExpectedTypeHint (← mkAppM (if s.atFirst then ``Wrote.all else ``Wrote.parts) #[h, s.index, same, ← mkAppOptM ``Or.inl #[none, ← mkAppM ``LE.le #[← lengthOf s.list, s.index], same]]) says
  let parts ← onTuple r.S a.states.size (← mkLambdaFVars a.states parts)
  let proof := mkAppN (mkConst ``kept) #[r.S, r.R, r.M, r.C, ← tuple a.init, result, I, P, pass, parts, r.proof, ← a.startsStore s]
  let C ← withLocalDeclD `x r.S fun x => mkLambdaFVars #[x] (mkAnd (r.C.beta #[x]) (P.beta #[x]))
  return { r with C, proof, stored := #[← mkLambdaFVars a.states says] }

/-- The results that some end of the loop gives as a constant. -/
def At.constants (a : At) : MetaM (Array Expr) := do
  let mut out := #[]
  for p in a.done do
    for r in a.ran.results, v in p.outcome.getAppArgs do
      unless v.hasFVar do
        let e ← mkEq r v
        unless out.contains e do out := out.push e
  return out

/-- Whether something is known about a map or a list that a loop built. -/
def aboutBuilt : MetaM Bool := do
  return (← getLCtx).any fun d => !d.isImplementationDetail && (d.type.find? fun e => e.isConstOf ``Among || e.isConstOf ``Keys || e.isConstOf ``Pairs || e.isConstOf ``tally).isSome

/-- The lists that a loop goes through, also those that another loop built. -/
def At.sources (a : At) : MetaM (Array Expr) := do
  let own := a.ran.loop.inputs
  unless ← aboutBuilt do return own
  let kept := a.states.zipIdx.filterMap fun (s, i) => if a.next.all fun p => (a.after p)[i]! == s then some a.init[i]! else none
  return own ++ kept.filter fun x => x.isFVar && !own.contains x

/-- The results that some end of the loop gives without the loop variables, but not
as a constant, such as whether two texts are equal that the loop does not change. -/
def At.settled (a : At) : MetaM (Array Expr) := do
  let mut out := #[]
  for p in a.done do
    for r in a.ran.results, v in p.outcome.getAppArgs do
      if v.hasFVar && (← inferType r).isConstOf ``Bool && !a.states.any (v.containsFVar ·.fvarId!) then
        let e ← mkEq r v
        unless out.contains e do out := out.push e
  return out

/-- Write `i` for `↑i.toNat` where the loop variable `i` is known not to be negative. -/
macro "back_to_index" : tactic => `(tactic| (try simp (discharger := omega) only [Int.toNat_of_nonneg]))

/-- What a walk says about the results, with proofs. -/
def At.walked (a : At) (w : Walk) : TacticM (Array (Expr × Expr)) := do
  let r := a.ran
  let one := toExpr (1 : Int)
  let plus (e : Expr) : MetaM Expr := mkAppM ``HAdd.hAdd #[e, one]
  let first := w.index.replaceFVars a.states a.init
  let each (lo hi : Expr) := mkApp3 (mkConst ``Each) lo hi w.passed
  let edge : MetaM Expr := if w.up then return first else plus first
  let seen (v : Expr) : MetaM Expr := do if w.up then return each first v else return each (← plus v) (← plus first)
  -- Where it can have got to.
  let mut ends := #[]
  for x in r.results do
    if (← inferType x).isConstOf ``Int then ends := ends.push x
  if w.up then ends := ends ++ (← sizes (← a.sources)).filter (!ends.contains ·) 
    -- A loop that compares neighbours stops before the first element.
    else ends := ends ++ #[toExpr (-1 : Int), toExpr (0 : Int)]
  let mut intEnds := #[]
  for e in ends do if (← inferType e).isConstOf ``Int then intEnds := intEnds.push e
  let mut guards := #[none] ++ (← a.constants).map some
  -- An end with another result than a constant one.
  let settled ← a.settled
  for g in ← a.constants do
    let some (_, r, v) := g.eq? | continue
    unless settled.any (·.appFn!.appArg! == r) do continue
    if v.isConstOf ``Bool.true then guards := guards.push (some (← mkEq r (mkConst ``Bool.false)))
    if v.isConstOf ``Bool.false then guards := guards.push (some (← mkEq r (mkConst ``Bool.true)))
  let goal (guard : Option Expr) (e : Expr) : MetaM Expr := do
    let order ← if w.up then mkAppM ``LE.le #[e, w.index] else mkAppM ``LE.le #[w.index, e]
    match guard with | some g => mkArrow g order | none => return order
  let mut tries := #[]
  for e in intEnds do for g in guards do tries := tries.push (g, e)
  for p in a.done do
    let ok ← follow false a.states (a.facts ++ (← a.along p)) (← tries.mapM fun (g, e) => goal g e)
    tries := (tries.zip ok).filterMap fun (t, b) => if b then some t else none
  -- A guard is of no use where the same is true without it.
  let always := tries.filterMap fun (g, e) => if g.isNone then some e else none
  tries := tries.filter fun (g, e) => g.isNone || !always.contains e
  unless w.up do
    let all := tries.filterMap fun (g, e) => if e.int? == some (-1) then some g else none
    tries := tries.filter fun (g, e) => e.int? != some 0 || !all.contains g
  if tries.isEmpty then return #[]
  let facts ← tries.mapM fun (g, e) => do
    let fact ← seen e
    match g with | some g => mkArrow g fact | none => return fact
  let G := conj facts
  let I ← forStates r.S a.states (← seen w.index)
  let part (h : Expr) (e : Expr) : TacticM Expr := do
    let zero ← mkAppM ``Int.le_refl #[← edge]
    if w.up then mkAppM ``Each.part #[h, zero, ← settleFact (← mkAppM ``LE.le #[e, w.index])]
    else mkAppM ``Each.part #[h, ← settleFact (← mkAppM ``LE.le #[← plus w.index, ← plus e]), zero]
  let now ← seen w.index
  let body ← withFacts a.known fun _ => withFacts now fun h =>
    onPaths (fun e => do return mkAppN (mkConst ``Keeps) #[r.S, r.R, r.C, ← tuple r.results, I, G, r.view.beta #[e]])
      (fun e => do
        let args ← outcomeArgs e
        if isOutcome e "next" then withFacts (a.known args) fun _ => do
          let here ← proveBy (w.passed.beta #[mkApp (mkConst ``Int.toNat) w.index])
            `(tactic| (forget_runs; first | known | (back_to_index; known) | (subst_vars; first | known | (simp_all; done) | grind)))
          let after := w.index.replaceFVars a.states args
          if w.up then mkAppM ``Each.up #[h, here, ← settleFact (← mkAppM ``LE.le #[after, ← plus w.index])]
          else mkAppM ``Each.down #[h, here, ← settleFact (← mkAppM ``LE.le #[w.index, ← plus after])]
        else if isOutcome e "done" then withFacts (← mkEq (← tuple args) (← tuple r.results)) fun _ => do
          let proofs ← tries.mapM fun (g, e) => match g with
            | some g => withFacts g fun _ => part h e
            | none => part h e
          let mut (all, type) := (proofs.back!, facts.back!)
          for (p, t) in (proofs.zip facts).pop.reverse do
            all := mkApp4 (mkConst ``And.intro) t type p all
            type := mkAnd t type
          return all
        else return mkConst ``True.intro) (r.loop.step.beta a.states)
  let pass ← onTuple r.S a.states.size (← mkLambdaFVars a.states body)
  let start ← mkAppOptM ``Each.start #[none, none, w.passed, ← mkAppM ``Int.le_refl #[← edge]]
  let proof := mkAppN (mkConst ``alone) #[r.S, r.R, r.M, r.C, ← tuple a.init, ← tuple r.results, I, G, pass, r.proof, start]
  return #[(G, proof)]

/-- Facts about the results that are true at every end of a loop: how large they
are, and what the loop found there. With `held`, only for a loop that returns
something that it does not change. -/
def At.found (a : At) (held := false) : TacticM (Array (Expr × Expr)) := do
  let r := a.ran
  let mut kept := #[]
  -- What no pass changes, such as the bytes of a reader.
  for (s, i) in a.states.zipIdx do
    unless a.next.all fun p => (a.after p)[i]! == s do continue
    for (x, k) in r.results.zipIdx do
      if !a.done.isEmpty && a.done.all fun p => p.outcome.getAppArgs[k]! == s then kept := kept.push (← mkEq x a.init[i]!)
  if held && kept.isEmpty then return #[]
  let constants ← a.constants
  let other (e : Expr) : TacticM Expr := return constants.foldr mkOr e
  let mut limits := #[]
  for x in r.results do
    unless (← inferType x).isConstOf ``Int do continue
    limits := limits.push (← mkAppM ``LE.le #[toExpr (0 : Int), x])
    for n in ← sizes r.loop.inputs do
      if (← inferType n).isConstOf ``Int && n != x then
        limits := (limits.push (← mkAppM ``LT.lt #[x, n])).push (← mkAppM ``LE.le #[x, n])
  -- What holds at every end, or else at those that do not give a constant.
  let either ← limits.mapM fun e => return #[e, ← other e]
  let mut ok := either.map fun _ => #[true, true]
  for p in a.done do
    let now ← follow false a.states (a.facts ++ (← a.along p)) either.flatten
    ok := ok.mapIdx fun i was => #[was[0]! && now[2 * i]!, was[1]! && now[2 * i + 1]!]
  limits := (either.zip ok).filterMap fun (e, ok) => if ok[0]! then some e[0]! else if ok[1]! then some e[1]! else none
  let mut facts := limits
  for p in a.done do
    for x in r.results, v in p.outcome.getAppArgs do
      unless a.states.any (v.containsFVar ·.fvarId!) && (← inferType v).isConstOf ``Int do continue
      for c in p.conds do
        let c := put c v x
        if c.containsFVar x.fvarId! && !plain c && !a.states.any (c.containsFVar ·.fvarId!) then facts := facts.push (← other c)
  for e in ← a.settled do facts := facts.push (← other e)
  let mut out := kept
  if !limits.isEmpty then
    facts := facts[limits.size:].toArray
    out := out.push (conj limits)
  out := out ++ facts
  out.filterMapM fun G => limited 50000 (otherwise := none) do
    let (I, pass) ← a.proveKeeps #[] G
    return some (G, mkAppN (mkConst ``alone) #[r.S, r.R, r.M, r.C, ← tuple a.init, ← tuple r.results, I, G, pass, r.proof, mkConst ``True.intro])

/-- If the loop ends with a constant because it found some element, that element,
with a proof that there is one. -/
def At.witnesses (a : At) (w : Walk) : TacticM (Array (Expr × Expr)) := do
  let r := a.ran
  let first := w.index.replaceFVars a.states a.init
  let here := mkApp (mkConst ``Int.toNat) w.index
  let mut out := #[]
  let mut ends : Array (Array Expr × Array Path) := #[]
  for p in a.done do
    let values := p.outcome.getAppArgs
    if values.any (·.hasFVar) || values.isEmpty then continue
    match ends.findIdx? (·.1 == values) with
    | some i => ends := ends.modify i fun (v, ps) => (v, ps.push p)
    | none => ends := ends.push (values, #[p])
  for (values, ps) in ends do
    let mut limits := #[← mkAppM (if w.up then ``LE.le else ``GE.ge) #[w.index, first]]
    for n in ← sizes r.loop.inputs do
      if (← inferType n).isConstOf ``Int then limits := limits.push (← mkAppM ``LT.lt #[w.index, n])
    for p in ps do limits := keep limits (← follow false a.states (a.facts ++ (← a.along p)) limits)
    let guard := conj (← equations r.results values)
    let some fact ← withLocalDeclD `j (mkConst ``Nat) fun j => do
      let conds := ps.map fun p => p.conds.map (put · here j) |>.filter fun c => c.containsFVar j.fvarId! && !a.states.any (c.containsFVar ·.fvarId!)
      if conds.any (·.isEmpty) then return none
      let int ← mkAppOptM ``Nat.cast #[mkConst ``Int, none, j]
      let found := (conds.map conj).pop.foldr mkOr (conj conds.back!)
      return some (← mkLambdaFVars #[j] (← mkArrow guard (conj (limits.map (put · w.index int) |>.push found)))) | continue
    let G := mkApp2 (mkConst ``Exists [1]) (mkConst ``Nat) fact
    let proof? ← limited 50000 (otherwise := none) do
      let I ← forStates r.S a.states (mkConst ``True)
      let body ← withFacts a.known fun _ => withFacts (mkConst ``True) fun _ =>
        onPaths (fun e => do return mkAppN (mkConst ``Keeps) #[r.S, r.R, r.C, ← tuple r.results, I, G, r.view.beta #[e]])
          (fun e => do
            if isOutcome e "next" then withFacts (a.known (← outcomeArgs e)) fun _ => return mkConst ``True.intro
            else if isOutcome e "done" then withFacts (← mkEq (← tuple (← outcomeArgs e)) (← tuple r.results)) fun _ => do
              return mkAppN (mkConst ``Exists.intro [1]) #[mkConst ``Nat, fact, here, ← settleFact (fact.beta #[here])]
            else return mkConst ``True.intro) (r.loop.step.beta a.states)
      let pass ← onTuple r.S a.states.size (← mkLambdaFVars a.states body)
      return some (mkAppN (mkConst ``alone) #[r.S, r.R, r.M, r.C, ← tuple a.init, ← tuple r.results, I, G, pass, r.proof, mkConst ``True.intro])
    if let some proof := proof? then out := out.push (G, proof)
  return out

/-- `n` is how many of the first `i` elements have the property `p`. -/
def Tally {α : Type} (l : List α) (p : α → Bool) (n i : Int) : Prop := 0 ≤ i ∧ n = (l.take i.toNat).countP p

theorem Tally.limits {α : Type} {l : List α} {p : α → Bool} {n i : Int} (h : Tally l p n i) : 0 ≤ n ∧ n ≤ i := by
  have := List.countP_le_length (p := p) (l := l.take i.toNat)
  have := List.length_take_le i.toNat l
  have := h.1; have := h.2
  omega

theorem Tally.start {α : Type} (l : List α) (p : α → Bool) {n i : Int} (hn : n = 0) (hi : i = 0) : Tally l p n i := by
  subst hn hi; exact ⟨by decide, by simp⟩

theorem Tally.pass {α : Type} {l : List α} {p : α → Bool} {n i n' i' : Int} (h : Tally l p n i) (d : α)
    (low : i < l.length) (hi : i' = i + 1) (hn : n' = n + if p ((l[i.toNat]?).getD d) then 1 else 0) : Tally l p n' i' := by
  obtain ⟨zero, same⟩ := h
  refine ⟨by omega, ?_⟩
  have small : i.toNat < l.length := by omega
  rw [hn, hi, same, show (i + 1).toNat = i.toNat + 1 by omega, List.take_succ, List.getElem?_eq_getElem small,
    List.countP_append]
  simp only [Option.getD_some, Option.toList_some, List.countP_singleton]
  split <;> simp

theorem Tally.hit {α : Type} {l : List α} {p : α → Bool} {n i n' i' : Int} (h : Tally l p n i) (d : α)
    (low : i < l.length) (hi : i' = i + 1) (hn : n' = n + 1) (yes : p ((l[i.toNat]?).getD d) = true) : Tally l p n' i' :=
  h.pass d low hi (by rw [hn, yes]; rfl)

theorem Tally.miss {α : Type} {l : List α} {p : α → Bool} {n i n' i' : Int} (h : Tally l p n i) (d : α)
    (low : i < l.length) (hi : i' = i + 1) (hn : n' = n) (no : p ((l[i.toNat]?).getD d) = false) : Tally l p n' i' :=
  h.pass d low hi (by rw [hn, no]; simp)

theorem Tally.all {α : Type} {l : List α} {p : α → Bool} {n i : Int} (h : Tally l p n i) (last : l.length ≤ i) :
    n = l.countP p := by
  rw [h.2, List.take_of_length_le (by omega)]

/-- The list and the index of an element that `e` stands for, with a value for one that is not there. -/
def read? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``Option.getD 3 then element? (e.getArg! 1) else none

/-- What is known about a result that counts the elements with some property. Sorting
a list does not change it. -/
def At.counts (a : At) : TacticM (Array (Expr × Expr)) := do
  let r := a.ran
  let mut out := #[]
  for (x, i) in r.results.zipIdx do
    let values := a.done.map (·.outcome.getAppArgs[i]!)
    let some n := values[0]? | continue
    if values.any (· != n) || !a.states.contains n || !(← inferType n).isConstOf ``Int then continue
    let next (args : Array Expr) := n.replaceFVars a.states args
    let hits := a.next.filter fun p => next (a.after p) != n
    -- The element that decides if this pass counts one.
    let changing (e : Expr) := (read? e).any fun (l, i) =>
      i.isAppOfArity ``Int.toNat 1 && !a.states.any (l.containsFVar ·.fvarId!) && a.states.any (i.containsFVar ·.fvarId!)
    let some e := (hits.flatMap (·.conds)).findSome? fun c => (argsFirst c #[]).find? changing | continue
    let some (l, place) := read? e | continue
    let index := place.appArg!
    let about := hits.map fun p => p.conds.filter fun c => (c.find? (· == e)).isSome
    if about.any (·.isEmpty) then continue
    let type ← inferType e
    let found? ← withLocalDeclD `y type fun y => do
      let cases := about.map fun cs => conj (cs.map (put · e y))
      let holds := cases.pop.foldr mkOr cases.back!
      if a.states.any fun s => holds.containsFVar s.fvarId! then return none
      return some (← mkLambdaFVars #[y] (← mkDecide holds))
    let some p := found? | continue
    let d := e.getArg! 2
    let proof? ← limited 100000 (otherwise := none) do
      let G ← mkEq x (← mkAppOptM ``Nat.cast #[mkConst ``Int, none, ← mkAppM ``List.countP #[p, l]])
      let tally (n i : Expr) := mkAppM ``Tally #[l, p, n, i]
      let here ← tally n index
      let I ← forStates r.S a.states here
      let motive ← withLocalDeclD `z r.R fun z => do mkLambdaFVars #[z] (put G x (← fields r.results.size z)[i]!)
      let body ← withFacts a.known fun _ => withFacts here fun h => do
        let limits ← mkAppM ``Tally.limits #[h]
        return .app (← withFacts (← inferType limits) fun _ =>
          onPaths (fun e => do return mkAppN (mkConst ``Keeps) #[r.S, r.R, r.C, ← tuple r.results, I, G, r.view.beta #[e]])
            (fun o => do
              let args := o.getAppArgs
              if isOutcome o "next" then withFacts (a.known args) fun _ => do
                let (n', i') := (next args, index.replaceFVars a.states args)
                let low ← settleFact (← mkAppM ``LT.lt #[index, ← lengthOf l])
                let up ← settleFact (← mkEq i' (← mkAppM ``HAdd.hAdd #[index, toExpr (1 : Int)]))
                let has (b : Name) : TacticM Expr := do settleFact (← mkEq (p.beta #[e]) (mkConst b))
                let given (b : Name) : MetaM Expr := mkEq (mkApp p e) (mkConst b)
                if n' == n then mkAppM ``Tally.miss #[h, d, low, up, ← mkEqRefl n, ← mkExpectedTypeHint (← has ``Bool.false) (← given ``Bool.false)]
                else
                  let more ← settleFact (← mkEq n' (← mkAppM ``HAdd.hAdd #[n, toExpr (1 : Int)]))
                  mkAppM ``Tally.hit #[h, d, low, up, more, ← mkExpectedTypeHint (← has ``Bool.true) (← given ``Bool.true)]
              else if isOutcome o "done" then withFacts (← mkEq (← tuple args) (← tuple r.results)) fun same => do
                let all ← mkAppM ``Tally.all #[h, ← settleFact (← mkAppM ``LE.le #[← lengthOf l, index])]
                mkEqMP (← mkCongrArg motive same) (← mkExpectedTypeHint all (motive.beta #[← tuple args]))
              else return mkConst ``True.intro) (r.loop.step.beta a.states)) limits
      let pass ← onTuple r.S a.states.size (← mkLambdaFVars a.states body)
      let start ← outside a.states do
        mkAppM ``Tally.start #[l, p, ← settleFact (← mkEq (next a.init) (toExpr (0 : Int))),
          ← settleFact (← mkEq (index.replaceFVars a.states a.init) (toExpr (0 : Int)))]
      return some (G, mkAppN (mkConst ``alone) #[r.S, r.R, r.M, r.C, ← tuple a.init, ← tuple r.results, I, G, pass, r.proof, start])
    if let some fact := proof? then out := out.push fact
  return out

/-- What holds for each element of a list also holds for each one of the sorted list. -/
theorem Each.moved {α : Type} {l ys : List α} (perm : ys.Perm l) (Q : α → Prop) (d : α)
    (h : Each 0 l.length fun j => Q ((l[j]?).getD d)) : Each 0 ys.length fun j => Q ((ys[j]?).getD d) := by
  intro j _ high
  have low : j < ys.length := by omega
  obtain ⟨k, hk, same⟩ := List.getElem_of_mem (perm.mem_iff.mp (List.getElem_mem low))
  have := h k (by omega) (by omega)
  simp only [List.getElem?_eq_getElem low, List.getElem?_eq_getElem hk, Option.getD_some] at *
  rwa [← same]

/-- The property and the default for `Each.moved`, if `e` says something about each element of `list`. -/
def eachOf? (list e : Expr) : MetaM (Option (Expr × Expr)) := do
  let (``Each, #[lo, hi, .lam _ _ body _]) := e.getAppFnArgs | return none
  unless lo.int? == some 0 && hi == (← lengthOf list) do return none
  let some x := body.find? fun x => match read? x with
      | some (l, .bvar 0) => l == list
      | _ => false
    | return none
  let α ← inferType (x.getArg! 2)
  let Q ← withLocalDeclD `x α fun y => do
    let rest := body.replace fun z => if z == x then some y else none
    if rest.hasLooseBVars then return none
    return some (← mkLambdaFVars #[y] rest)
  return Q.map (·, x.getArg! 2)

/-- What is known about a result that is the sorted version of a list that the loop
builds: there is such a list, with what holds for it at the end of the loop. -/
def At.sorts (a : At) : TacticM (Array (Expr × Expr)) := do
  let r := a.ran
  let mut out := #[]
  for (x, i) in r.results.zipIdx do
    let values := a.done.map (·.outcome.getAppArgs[i]!)
    let some v := values[0]? | continue
    let some s := RuleSort.sorted? v | continue
    -- A list of the keys of a map is about that map.
    let list := (RuleSort.keysOf? s.original).getD s.original
    if values.any (· != v) || !a.states.contains list then continue
    let proof? ← limited 100000 (otherwise := none) do
      let others := a.states.filter (· != list)
      let only (e : Expr) := e.containsFVar list.fvarId! && !others.any (e.containsFVar ·.fvarId!)
      let size ← lengthOf list
      let inputs ← (← sizes r.loop.inputs).filterM fun n => return (← inferType n).isConstOf ``Int && n != size
      let mut sizes_ := (← inputs.mapM (mkEq size ·)) ++ (← inputs.mapM fun n => mkAppM ``LE.le #[size, n])
      for p in a.done do sizes_ := keep sizes_ (← follow false a.states (a.facts ++ (← a.along p)) sizes_)
      let says := (a.facts.flatMap conjuncts).filter only ++ sizes_
      let proofs ← RuleSort.about s
      let moved ← says.zipIdx.filterMapM fun (e, i) => do return (← eachOf? list e).map (i, ·)
      let movedOf (h : Expr) (Q d : Expr) : MetaM Expr := do
        let proof ← mkAppOptM ``Each.moved #[none, none, none, proofs[0]!, Q, d, h]
        mkExpectedTypeHint proof (← Core.betaReduce (← inferType proof))
      let types ← proofs.mapM (inferType ·)
      let types := types ++ (← moved.mapM fun (i, Q, d) => do withLocalDeclD `h says[i]! fun h => do inferType (← movedOf h Q d))
      -- What holds for a list `l` and the result `y`.
      let fact (l y : Expr) : Expr := conj ((says ++ types).map fun e => put (put e v y) list l)
      let type ← inferType list
      let holds ← withLocalDeclD `l type fun l => do mkLambdaFVars #[l] (fact l x)
      let G := mkApp2 (mkConst ``Exists [1]) type holds
      let I ← forStates r.S a.states (mkConst ``True)
      let motive ← withLocalDeclD `z r.R fun z => do mkLambdaFVars #[z] (fact list (← fields r.results.size z)[i]!)
      let body ← withFacts a.known fun _ => withFacts (mkConst ``True) fun _ =>
        onPaths (fun e => do return mkAppN (mkConst ``Keeps) #[r.S, r.R, r.C, ← tuple r.results, I, G, r.view.beta #[e]])
          (fun e => do
            if isOutcome e "next" then withFacts (a.known e.getAppArgs) fun _ => return mkConst ``True.intro
            else if isOutcome e "done" then withFacts (← mkEq (← tuple (← outcomeArgs e)) (← tuple r.results)) fun same => do
              let first ← says.mapM (settleFact ·)
              let parts := first ++ proofs ++ (← moved.mapM fun (i, Q, d) => movedOf first[i]! Q d)
              let all ← parts.pop.foldrM (fun p q => mkAppM ``And.intro #[p, q]) parts.back!
              let all ← mkEqMP (← mkCongrArg motive same) (← mkExpectedTypeHint all (motive.beta #[← tuple (← outcomeArgs e)]))
              return mkAppN (mkConst ``Exists.intro [1]) #[type, holds, list, all]
            else return mkConst ``True.intro) (r.loop.step.beta a.states)
      let pass ← onTuple r.S a.states.size (← mkLambdaFVars a.states body)
      return some (G, mkAppN (mkConst ``alone) #[r.S, r.R, r.M, r.C, ← tuple a.init, ← tuple r.results, I, G, pass, r.proof, mkConst ``True.intro])
    if let some fact := proof? then out := out.push fact
  return out

/-! ### Maps and lists that a loop builds

A loop that goes through a list fills a map with keys that it computes from the
elements, and often builds a list along with it. The facts about these are not in
the rule. They say which keys the map has, which elements the list has, and that
no two of them are the same. -/

/-- An entry that a pass writes, or an element that it appends, for the element
at the index that the pass looks at. All are functions of that index. -/
structure Entry where
  /-- The conditions about flags on the pass, which say which of several loops it belongs to. -/
  phase : Array Expr
  index : Expr
  /-- The number of passes, if the loop goes through a list. -/
  size : Expr
  /-- What has to be true for the element. -/
  conds : Array Expr
  key : Expr
  value? : Option Expr
  deriving Inhabited

/-- What a pass does to a map or list. -/
inductive Change where
  | keep
  | put (key value : Expr)
  | delete (key : Expr)
  | append (element : Expr)
  | other
  deriving BEq

def change (old new : Expr) : Change := Id.run do
  if new == old then return .keep
  if new.isAppOfArity ``List.cons 3 && new.appArg! == old then
    if let (``Prod.mk, #[_, _, k, v]) := (new.getArg! 1).getAppFnArgs then return .put k v
  if new.isAppOfArity ``List.filter 3 && new.appArg! == old then
    -- `fun entry => !(entry.1 == k)`
    if let .lam _ _ body _ := new.getArg! 1 then
      if let some same := body.find? (·.isAppOfArity ``BEq.beq 4) then
        let k := same.appArg!
        unless k.hasLooseBVars do return .delete k
  if new.isAppOfArity ``HAppend.hAppend 6 && new.getArg! 4 == old then
    if let (``List.cons, #[_, x, rest]) := (new.getArg! 5).getAppFnArgs then
      if rest.isAppOf ``List.nil then return .append x
  return .other

/-- Show that a loop ends without a panic, also if it is several in a row. -/
def analyzeAny (l : Loop) (maps : Bool) : TacticM Search := do
  if maps || (← aboutBuilt) then try return ← analyzePhases l catch _ => pure ()
  try return ← analyze l catch _ => pure ()
  try return ← analyzePhases l catch _ => pure ()
  -- The slower attempt can say more about the results. If it is certain that the
  -- loop ends, it is not worth minutes.
  let some plain ← limited 200000 (otherwise := none) (some <$> analyzePlain l) | analyze l (hard := true)
  limited 200000 (otherwise := plain) (analyze l (hard := true))

/-- Whether this is the type of a map: a list of pairs. -/
def isMapType (t : Expr) : Bool := t.isAppOfArity ``List 1 && t.appArg!.isAppOfArity ``Prod 2

def lookupIn (m k : Expr) : MetaM Expr := mkAppM ``List.lookup #[k, m]
/-- The map `m` has the key `k`. -/
def hasKey (m k : Expr) : MetaM Expr := do mkEq (← mkAppM ``Option.isSome #[← lookupIn m k]) (mkConst ``Bool.true)

def castInt (n : Expr) : MetaM Expr := mkAppOptM ``Nat.cast #[mkConst ``Int, none, n]

def eachOf (hi : Expr) (Q : Expr → MetaM Expr) : MetaM Expr := do
  return mkApp3 (mkConst ``Each) (toExpr (0 : Int)) hi (← withLocalDeclD `j (mkConst ``Nat) fun j => do mkLambdaFVars #[j] (← Q j))
def amongOf (hi : Expr) (Q : Expr → MetaM Expr) : MetaM Expr := do
  return mkApp3 (mkConst ``Among) (toExpr (0 : Int)) hi (← withLocalDeclD `j (mkConst ``Nat) fun j => do mkLambdaFVars #[j] (← Q j))
def keysOf (α : Expr) (P : Expr → MetaM Expr) : MetaM Expr := do
  return mkApp2 (mkConst ``Keys) α (← withLocalDeclD `k α fun k => do mkLambdaFVars #[k] (← P k))

/-- The number that `e` is after it wraps around. -/
def wrapped? (e : Expr) : Option Expr := do
  let (``BitVec.toInt, #[_, w]) := e.getAppFnArgs | none
  let (``BitVec.ofInt, #[_, x]) := w.getAppFnArgs | none
  return x

def At.phase (a : At) (p : Path) : Array Expr := flagsOf a.states p

/-- A fact without its conditions about flags, if they hold. -/
def withoutFlags (flags : Array Expr) : Expr → Option Expr
  | e@(.forallE _ c body _) =>
    if !body.hasLooseBVars && (flag? c).isSome then
      if flags.contains c then withoutFlags flags body else none
    else some e
  | e => some e

/-- The loops in a pass: the flags, what each one looks at, and the number of its passes. -/
def At.entries (a : At) (p : Path) (key : Expr) (value? : Option Expr) : TacticM (Option Entry) := do
  let phase := a.phase p
  let peers := a.next.filter fun q => a.phase q == phase
  -- What no pass of this loop changes.
  let fixed := (a.states.zipIdx.filter fun (s, i) => peers.all fun q => (a.after q)[i]! == s || (a.after q)[i]!.isAppOf ``List.nil).map (·.1)
  let always := a.states.zipIdx.filter fun (s, i) => a.next.all fun q => (a.after q)[i]! == s
  let toFirst (e : Expr) := e.replaceFVars (always.map (·.1)) (always.map fun (_, i) => a.init[i]!)
  let resolved := a.facts.filterMap fun e => do
    let (_, s, x) ← (withoutFlags phase e).bind (·.eq?)
    guard (a.states.contains s && !a.states.any (x.containsFVar ·.fvarId!))
    return (s, x)
  let mut places := #[]
  for e in (p.conds.push key ++ value?.toArray).flatMap (argsFirst · #[]) do
    if let some (l, i) := element? e then
      if let (``Int.toNat, #[v]) := i.getAppFnArgs then
        -- What this loop goes through can be known from before it.
        let l := resolved.foldl (fun l (s, x) => put l s x) (toFirst l)
        if a.states.any (v.containsFVar ·.fvarId!) && !a.states.any (l.containsFVar ·.fvarId!) && !places.any (·.1 == v) then
          places := places.push (v, l)
  for (v, l) in places do
    let size ← toInteger (← mkAppM ``List.length #[l])
    let entry? ← withLocalDeclD `j (mkConst ``Nat) fun j => do
      let int ← castInt j
      let general (e : Expr) : Option Expr :=
        let e := toFirst (put (put e (mkApp (mkConst ``Int.toNat) v) j) v int)
        if a.states.any fun s => e.containsFVar s.fvarId! && !fixed.contains s then none else some e
      let some k := general key | return none
      unless k.containsFVar j.fvarId! do return none
      -- That the index is inside of the list says nothing about the element.
      let inside (c : Expr) : Bool := match c.getAppFnArgs with
        | (``LT.lt, #[_, _, x, _]) => x == int
        | (``And, #[a, b]) => a.isAppOf ``LE.le && b.isAppOf ``LT.lt && b.getArg! 2 == int
        | _ => false
      let conds := (p.conds.filterMap general).filter fun c => c.containsFVar j.fvarId! && !plain c && !inside c
      return some { phase, index := v, size, conds := ← conds.mapM (mkLambdaFVars #[j] ·), key := ← mkLambdaFVars #[j] k
                    value? := ← (value?.bind general).mapM (mkLambdaFVars #[j] ·) : Entry }
    if entry?.isSome then return entry?
  return none

/-- The number of elements that a loop is done with before a pass, in each phase:
those up to the index while it runs, and all of them later. Leaves out the phases
before it. -/
def Entry.ends (e : Entry) (phases : Array (Array Expr)) : Array (Array Expr × Expr) :=
  if phases.size ≤ 1 then #[(#[], e.index)] else
  let own := (phases.idxOf? e.phase).getD 0
  phases.zipIdx.filterMap fun (ph, i) => if i < own then none else some (ph, if i == own then e.index else e.size)

/-- The same number in one of the phases, if the loop has started there. -/
def Entry.end? (e : Entry) (phases : Array (Array Expr)) (ph : Array Expr) : Option Expr :=
  (e.ends phases).find? (·.1 == ph || phases.size ≤ 1) |>.map (·.2)

/-- Use one entry for two paths that do the same whether some condition holds or not. -/
def mergeEntries (es : Array Entry) : Array Entry := Id.run do
  let same (a b : Entry) : Bool := a.phase == b.phase && a.index == b.index && a.key == b.key && a.value? == b.value?
  let mut es := es
  for _ in [0:es.size] do
    let mut found := none
    for i in [0:es.size] do
      for j in [0:es.size] do
        let (a, b) := (es[i]!, es[j]!)
        if found.isSome || i == j || !same a b then continue
        let more := a.conds.filter (!b.conds.contains ·)
        let others := b.conds.filter (!a.conds.contains ·)
        if more.isEmpty then found := some (i, j, a.conds)
        else if let (#[.lam _ _ c _], #[.lam _ _ d _]) := (more, others) then
          if d == mkNot c || c == mkNot d then found := some (i, j, a.conds.filter b.conds.contains)
    let some (i, j, conds) := found | return es
    let a := { es[i]! with conds }
    es := (es.zipIdx.filter fun (_, k) => k != i && k != j).map (·.1) |>.push a
  return es

/-- What a pass appends to the list that the map `m` has for the key `k`, if it
writes `v` there. -/
def appendedAt? (m k v : Expr) : Option Expr := do
  guard (v.isAppOfArity ``HAppend.hAppend 6)
  let (``Option.getD, #[_, look, none_]) := (v.getArg! 4).getAppFnArgs | none
  guard (none_.isAppOf ``List.nil && look.isAppOfArity ``List.lookup 5 && look.getArg! 3 == k && look.getArg! 4 == m)
  let (``List.cons, #[_, x, rest]) := (v.getArg! 5).getAppFnArgs | none
  guard (rest.isAppOf ``List.nil)
  return x

/-- The guesses about a map from `α` to lists of `γ` in which every pass appends
its element to the list for some key: which elements each list has, that every
element is in the list for its key, and how long the lists are. -/
def At.groups (a : At) (phases : Array (Array Expr)) (m first α γ none_ : Expr) (changes : Array (Path × Change))
    (tallies : Array (Array Expr) → Array Expr → Expr → Array (Entry × Expr) → MetaM Expr) : TacticM (Array (Array Expr)) := do
  unless first.isAppOf ``List.nil do return #[]
  let some z ← zero? γ | return #[]
  let mut adds := #[]
  for (p, c) in changes do
    match c with
    | .keep => pure ()
    | .put k v =>
      let some x := appendedAt? m k v | return #[]
      let some e ← a.entries p k x | return #[]
      adds := adds.push e
    | _ => return #[]
  adds := mergeEntries adds
  if adds.isEmpty then return #[]
  let under (ph : Array Expr) (e : Expr) : MetaM Expr := if phases.size ≤ 1 then return e else ph.foldrM implies e
  let group (q : Expr) : MetaM Expr := do mkAppM ``Option.getD #[← lookupIn m q, none_]
  let size (q : Expr) : MetaM Expr := do lengthOf (← group q)
  let at_ (q i : Expr) : MetaM Expr := do mkAppM ``Option.getD #[← getAt (← group q) i, z]
  let mut out := #[]
  for ph in phases do
    -- Some element so far that has the key `q`, and for which `more` is true.
    let some_ (q : Expr) (more : Entry → Expr → MetaM (Array Expr)) : MetaM Expr := do
      let parts ← adds.filterMapM fun e => do
        let some hi := e.end? phases ph | return none
        some <$> amongOf hi fun j => return conj ((e.conds.map (·.beta #[j])).push (← mkEq (e.key.beta #[j]) q) ++ (← more e j))
      return if parts.isEmpty then mkConst ``False else parts.pop.foldr mkOr parts.back!
    out := out.push #[← under ph (← keysOf α fun q => do eachOf (← size q) fun i => some_ q fun e j => do
      return (← e.value?.mapM fun v => do mkEq (v.beta #[j]) (← at_ q i)).toArray)]
    out := out.push #[← under ph (← keysOf α fun q => do
      mkArrow (← mkAppM ``LT.lt #[toExpr (0 : Int), ← size q]) (← some_ q fun _ _ => return #[]))]
    out := out.push #[← under ph (← keysOf α fun q => do mkEq (← size q) (← tallies phases ph q (adds.map fun e => (e, e.key))))]
    let ends := adds.filterMap fun e => (e.end? phases ph).map (e.phase, ·)
    let ends := ends.foldl (fun out x => if out.contains x then out else out.push x) #[]
    if let some (_, first) := ends[0]? then
      let most ← ends[1:].toArray.foldlM (fun x (_, y) => mkAppM ``HAdd.hAdd #[x, y]) first
      out := out.push #[← under ph (← keysOf α fun q => do mkAppM ``LE.le #[← size q, most])]
  for e in adds do
    let some v := e.value? | continue
    for (ph, hi) in e.ends phases do
      out := out.push #[← under ph (← eachOf hi fun j => do
        let q := e.key.beta #[j]
        (e.conds.map (·.beta #[j])).foldrM implies (← amongOf (← size q) fun i => do mkEq (← at_ q i) (v.beta #[j])))]
  return out

/-- The guesses about numbers that a loop takes from a map that it only reads, such
as the greatest one: what is known for all values of the map. -/
def At.taken (a : At) : TacticM (Array (Array Expr)) := do
  let mut out := #[]
  for i in [0:a.states.size] do
    let (s, first) := (a.states[i]!, a.init[i]!)
    unless first.isFVar && a.next.all fun p => (a.after p)[i]! == s do continue
    unless isMapType (← whnfR (← inferType s)) do continue
    let mut takes := #[]
    for j in [0:a.states.size] do
      let t := a.states[j]!
      unless (← inferType t).isConstOf ``Int do continue
      if a.next.any fun p => ((a.after p)[j]!.find? fun e => e.isAppOfArity ``List.lookup 5 && e.appArg! == s).isSome then takes := takes.push t
    if takes.isEmpty then continue
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let (``Keys, #[_, .lam _ _ body _]) := (← instantiateMVars d.type).getAppFnArgs | continue
      for part in conjuncts body do
        unless part.isAppOf ``LE.le || part.isAppOf ``LT.lt do continue
        let some value := part.find? fun e => e.isAppOfArity ``Option.getD 3 && (e.getArg! 1).isAppOfArity ``List.lookup 5 &&
          (e.getArg! 1).getArg! 3 == .bvar 0 && (e.getArg! 1).appArg! == first | continue
        for t in takes do
          let guess := put part value t
          unless guess.hasLooseBVars do out := out.push #[guess]
  return out

/-- The guesses about the maps and lists that a loop builds. Each is a list of
facts, the one that says most first. -/
def At.guessMaps (a : At) : TacticM (Array (Array Expr)) := do
  -- In the order in which they run, if that is known.
  let mut phases := (a.ran.loop.phases a.states a.paths).map (·.flags)
  if phases.isEmpty then for p in a.next do
    let ph := a.phase p
    unless phases.contains ph do phases := phases.push ph
  let under (ph : Array Expr) (e : Expr) : MetaM Expr := ph.foldrM implies e
  let mut out : Array (Array Expr) := #[]
  let mut maps := #[]
  let mut lists := #[]
  for i in [0:a.states.size] do
    let s := a.states[i]!
    let t ← whnfR (← inferType s)
    unless t.isAppOfArity ``List 1 do continue
    let changes := a.next.map fun p => (p, change s (a.after p)[i]!)
    if isMapType t then
      if changes.any fun (_, c) => c matches .put .. | .delete _ then maps := maps.push (s, a.init[i]!, changes)
    else if changes.any fun (_, c) => c matches .append _ then lists := lists.push (s, a.init[i]!, changes)
  if maps.isEmpty && !(← aboutBuilt) then return #[]
  -- What is true for all elements that one of the loops goes past.
  let passes ← a.next.mapM fun p => do
    let e? := ((p.conds.push p.outcome).flatMap (argsFirst · #[])).find? fun e => (element? e).any fun (_, i) => a.states.any (i.containsFVar ·.fvarId!)
    e?.bindM fun e => a.entries p e none
  for ph in phases do
    let own := (a.next.zip passes).filterMap fun (p, e) => if phases.size ≤ 1 || (a.phase p == ph && flagsHold a.states ph (a.after p)) then some e else none
    let some (some e) := own.find? (·.isSome) | continue
    out := out.push #[← under (if phases.size ≤ 1 then #[] else ph) (← mkAppM ``LE.le #[e.index, e.size])]
    let shared := e.conds.filter fun c => own.all fun o => o.any fun o => o.index == e.index && o.conds.contains c
    unless shared.isEmpty do
      for (ph, hi) in e.ends phases do
        out := out.push #[← under ph (← eachOf hi fun j => return conj (shared.map (·.beta #[j])))]
  out := out ++ (← a.taken)
  let empty (e : Expr) : MetaM Bool := do return e.isAppOf ``List.nil || (e.isAppOf ``List.replicate && (← whnf e).isAppOf ``List.nil)
  let tallies (phases : Array (Array Expr)) (ph : Array Expr) (q : Expr) (es : Array (Entry × Expr)) : MetaM Expr := do
    let mut sum : Option Expr := none
    for (e, key) in es do
      let some hi := e.end? phases ph | continue
      let ok ← withLocalDeclD `j (mkConst ``Nat) fun j => do mkLambdaFVars #[j] (conj (e.conds.map (·.beta #[j])))
      let t ← mkAppM ``tally #[hi, key, ok, q]
      sum := some (← match sum with | some x => mkAppM ``HAdd.hAdd #[x, t] | none => pure t)
    return sum.getD (toExpr (0 : Int))
  -- A number that counts the elements that are equal to something. One loop
  -- can count in a variable that the one before used for something else.
  let several := a.ran.loop.phases a.states a.paths
  for ph in phases do
    let own := if phases.size ≤ 1 then a.next else a.next.filter fun p => a.phase p == ph && flagsHold a.states ph (a.after p)
    let start := ((several.find? (·.flags == ph)).bind (·.starts[0]?)).getD a.init
    for i in [0:a.states.size] do
      let s := a.states[i]!
      unless (← inferType s).isConstOf ``Int && start[i]! == toExpr (0 : Int) do continue
      let mut counted := #[]
      let mut ok := true
      let mut same? : Option Expr := none
      for p in own do
        let now := (a.after p)[i]!
        if now == s then continue
        let some sum := wrapped? now | ok := false; break
        let (``HAdd.hAdd, #[_, _, _, _, x, y]) := sum.getAppFnArgs | ok := false; break
        let one := toExpr (1 : Int)
        unless (x == s && y == one) || (x == one && y == s) do ok := false; break
        -- The condition that says what the element is.
        let mut found := none
        for c in p.conds do
          let some (_, x, y) := c.eq? | continue
          if (← inferType x).isConstOf ``Bool then continue
          for (x, y) in [(x, y), (y, x)] do
            if found.isSome || a.states.any (y.containsFVar ·.fvarId!) || !(argsFirst x #[]).any (element? · |>.isSome) then continue
            if let some e ← a.entries { p with conds := p.conds.filter (· != c) } x none then found := some (e, y)
        let some (e, y) := found | ok := false; break
        if same?.any (· != y) then ok := false; break
        same? := some y
        counted := counted.push (e, e.key)
      let some q := same? | continue
      let first := (phases.idxOf? ph).getD 0
      if ok then for ph in phases[first:] do
        out := out.push #[← under (if phases.size ≤ 1 then #[] else ph) (← mkEq s (← tallies phases ph q counted))]
  let sizeOfMap (m : Expr) : MetaM Expr := do
    let α := (← whnfR (← inferType m)).appArg!.getAppArgs[0]!
    let β := (← whnfR (← inferType m)).appArg!.getAppArgs[1]!
    castInt (← mkAppM ``List.length #[← mkAppM ``List.eraseDups #[← mkAppM ``List.map #[← mkAppOptM ``Prod.fst #[α, β], m]]])
  for (m, first, changes) in maps do
    let (``Prod, #[α, β]) := (← whnfR (← inferType m)).appArg!.getAppFnArgs | continue
    let zero ← zero? β
    let mut puts := #[]
    let mut known := true
    for (p, c) in changes do
      match c with
      | .put k v =>
        match ← a.entries p k v with
        | some e => puts := puts.push e
        | none => known := false
      | .delete k =>
        -- What is deleted stays away.
        if let some e ← a.entries p k none then
          for (ph, hi) in e.ends phases do
            out := out.push #[← under ph (← eachOf hi fun j => do (e.conds.map (·.beta #[j])).foldrM implies (mkNot (← hasKey m (e.key.beta #[j]))))]
      | .other => known := false
      | _ => pure ()
    puts := mergeEntries puts
    -- The keys of the elements so far are in the map.
    for e in puts do
      for (ph, hi) in e.ends phases do
        let says (conds : Array Expr) : MetaM Expr := do
          under ph (← eachOf hi fun j => do (conds.map (·.beta #[j])).foldrM implies (← hasKey m (e.key.beta #[j])))
        out := out.push <| ← if e.conds.isEmpty then return #[← says #[]] else return #[← says #[], ← says e.conds]
      -- The value is a function of the key, so a later element with the same key does not change it.
      if let (some v, some z) := (e.value?, zero) then
        let own := put v.bindingBody! e.key.bindingBody! (mkConst ``Unit.unit)
        if v.bindingBody!.hasLooseBVars && !own.hasLooseBVars then
          for (ph, hi) in e.ends phases do
            out := out.push #[← under ph (← eachOf hi fun j => do
              (e.conds.map (·.beta #[j])).foldrM implies (← mkEq (← mkAppM ``Option.getD #[← lookupIn m (e.key.beta #[j]), z]) (v.beta #[j])))]
        else if v.bindingBody!.hasLooseBVars && puts.size == 1 then
          -- Otherwise the last element with a key counts.
          for (ph, hi) in e.ends phases do
            out := out.push #[← under ph (← eachOf hi fun j => do
              let next ← mkAppM ``HAdd.hAdd #[← castInt j, toExpr (1 : Int)]
              let later ← withLocalDeclD `i (mkConst ``Nat) fun i => do
                mkLambdaFVars #[i] (← (e.conds.map (·.beta #[i])).foldrM implies (mkNot (← mkEq (e.key.beta #[i]) (e.key.beta #[j]))))
              (e.conds.map (·.beta #[j])).foldrM implies <| ←
                mkArrow (mkApp3 (mkConst ``Each) next hi later) (← mkEq (← mkAppM ``Option.getD #[← lookupIn m (e.key.beta #[j]), z]) (v.beta #[j])))]
      -- If a pass goes on only with a key that is new, all of them are different.
      let own := a.next.filter fun p => a.phase p == e.phase
      if own.all fun p => p.conds.any fun c => (c.not?.any fun c => (c.find? (·.isAppOf ``List.lookup)).any (·.appArg! == m)) then
        let pairs ← withLocalDeclsDND #[(`i, mkConst ``Nat), (`j, mkConst ``Nat)] fun ys => do
          mkLambdaFVars ys (mkNot (← mkEq (e.key.beta #[ys[0]!]) (e.key.beta #[ys[1]!])))
        for (ph, hi) in e.ends phases do out := out.push #[← under ph (mkApp2 (mkConst ``Pairs) hi pairs)]
    -- Each entry is from one of the elements.
    if known && (← empty first) && !puts.isEmpty then
      for ph in phases do
        let from_ (exact : Bool) : MetaM Expr := do
          under (if phases.size ≤ 1 then #[] else ph) <| ← keysOf α fun q => do
            let parts ← puts.filterMapM fun e => do
              let some hi := e.end? phases ph | return none
              some <$> amongOf hi fun j => do
                let mut parts := (e.conds.map (·.beta #[j])).push (← mkEq (e.key.beta #[j]) q)
                if exact then if let (some v, some z) := (e.value?, zero) then
                  parts := parts.push (← mkEq (← mkAppM ``Option.getD #[← lookupIn m q, z]) (v.beta #[j]))
                return conj parts
            if parts.isEmpty then return mkNot (← hasKey m q) else mkArrow (← hasKey m q) (parts.pop.foldr mkOr parts.back!)
        let exact := puts.all fun e => match e.value? with
          | some v => v.isLambda && v.bindingBody!.hasLooseBVars
          | none => false
        out := out.push <| ← if exact then
            return #[← from_ true, ← from_ false]
          else return #[← from_ false]
    if let some z := zero then
      let value (q : Expr) : MetaM Expr := do mkAppM ``Option.getD #[← lookupIn m q, z]
      let written := changes.filterMap fun | (_, .put _ v) => some v | _ => none
      if β.isConstOf ``Bool && written.all (·.isConstOf ``Bool.true) then
        out := out.push #[← keysOf α fun q => do mkArrow (← hasKey m q) (← mkEq (← value q) (mkConst ``Bool.true))]
      -- A number that a pass computes from the one before, such as a count.
      if β.isConstOf ``Int && written.any fun v => (v.find? (·.isAppOf ``List.lookup)).any (·.appArg! == m) then
        let zero := toExpr (0 : Int)
        -- How many elements have the key, if each of them adds one.
        let one (k v : Expr) : MetaM Bool := do
          let some sum := wrapped? v | return false
          let old ← value k
          return sum == (← mkAppM ``HAdd.hAdd #[toExpr (1 : Int), old]) || sum == (← mkAppM ``HAdd.hAdd #[old, toExpr (1 : Int)])
        if known && (← empty first) && (← changes.allM fun | (_, .put k v) => one k v | (_, .keep) => return true | _ => return false) then
          for ph in phases do
            out := out.push #[← under (if phases.size ≤ 1 then #[] else ph) (← keysOf α fun q => do
              mkEq (← value q) (← tallies phases ph q (puts.map fun e => (e, e.key))))]
        let low ← keysOf α fun q => do mkAppM ``LE.le #[zero, ← value q]
        for e in puts do
          for (ph, hi) in e.ends phases do
            out := out.push #[← under ph (← keysOf α fun q => do return mkAnd (← mkAppM ``LE.le #[zero, ← value q]) (← mkAppM ``LE.le #[← value q, hi]))]
        out := (out.push #[low]).push #[← keysOf α fun q => do mkArrow (← hasKey m q) (← mkAppM ``LT.lt #[zero, ← value q])]
    if let (some z, (``List, #[γ])) := (zero, (← whnfR β).getAppFnArgs) then
      out := out ++ (← a.groups phases m first α γ z changes tallies)
    -- How many keys there are, if anyone asks.
    let size ← sizeOfMap m
    if a.paths.any fun p => (p.conds.push p.outcome).any fun e => (e.find? (· == size)).isSome then
      for e in puts do
        for (ph, hi) in e.ends phases do out := out.push #[← under ph (← mkAppM ``LE.le #[size, hi])]
  for (l, first, changes) in lists do
    unless ← empty first do continue
    let some z ← zero? (← whnfR (← inferType l)).appArg! | continue
    let size ← lengthOf l
    let at_ (j : Expr) : MetaM Expr := do mkAppM ``Option.getD #[← getAt l j, z]
    let mut adds := #[]
    let mut known := true
    for (p, c) in changes do
      match c with
      | .append x => match ← a.entries p x none with
        | some e => adds := adds.push (p, x, e)
        | none => known := false
      | .other => if !(← empty (a.after p)[a.states.idxOf l]!) then known := false
      | _ => pure ()
    -- It is not longer than what the loops went through.
    if known then
      for ph in phases do
        let mut hi : Array Expr := #[]
        for own in (adds.map fun (_, _, e) => e.phase).foldl (fun out e => if out.contains e then out else out.push e) #[] do
          if let some e := adds.find? fun (_, _, e) => e.phase == own then
            if let some n := e.2.2.end? phases ph then hi := hi.push n
        let some first := hi[0]? | continue
        out := out.push #[← under (if phases.size ≤ 1 then #[] else ph) (← mkAppM ``LE.le #[size, ← hi[1:].toArray.foldlM (fun x y => mkAppM ``HAdd.hAdd #[x, y]) first])]
    -- Each of its elements is one of those so far.
    if known then
      for ph in phases do
        let from_ (conds : Bool) : MetaM Expr := do
          under (if phases.size ≤ 1 then #[] else ph) <| ← eachOf size fun i => do
            let parts ← adds.filterMapM fun (_, _, e) => do
              let some hi := e.end? phases ph | return none
              some <$> amongOf hi fun j => do
                return conj ((if conds then e.conds.map (·.beta #[j]) else #[]).push (← mkEq (e.key.beta #[j]) (← at_ i)))
            return if parts.isEmpty then mkConst ``False else parts.pop.foldr mkOr parts.back!
        out := out.push <| ← if adds.any fun (_, _, e) => !e.conds.isEmpty then return #[← from_ true, ← from_ false] else return #[← from_ false]
    for (p, x, e) in adds do
      -- The elements so far are in the list.
      let within (conds : Array Expr) (ph : Array Expr) (hi : Expr) : MetaM Expr := do
        under ph (← eachOf hi fun j => do (conds.map (·.beta #[j])).foldrM implies (← amongOf size fun i => do mkEq (← at_ i) (e.key.beta #[j])))
      for (ph, hi) in e.ends phases do
        out := out.push <| ← if e.conds.isEmpty then return #[← within #[] ph hi] else return #[← within #[] ph hi, ← within e.conds ph hi]
      -- A pass that also puts the element in a map, under a key that it makes from the element.
      for (m, _, mapChanges) in maps do
        let some (_, .put k _) := mapChanges.find? (·.1.outcome == p.outcome) | continue
        let α ← inferType k
        let key? ← withLocalDeclD `x (← inferType x) fun y => do
          let k := put k x y
          if a.states.any (k.containsFVar ·.fvarId!) || !k.containsFVar y.fvarId! then return none else return some (← mkLambdaFVars #[y] k)
        let some key := key? | continue
        out := out.push #[← eachOf size fun j => do hasKey m (key.beta #[← at_ j])]
        out := out.push #[← keysOf α fun q => do mkArrow (← hasKey m q) (← amongOf size fun j => do mkEq (key.beta #[← at_ j]) q)]
        let pairs ← withLocalDeclsDND #[(`i, mkConst ``Nat), (`j, mkConst ``Nat)] fun ys => do
          mkLambdaFVars ys (mkNot (← mkEq (key.beta #[← at_ ys[0]!]) (key.beta #[← at_ ys[1]!])))
        out := out.push #[mkApp2 (mkConst ``Pairs) size pairs]
        unless key.bindingBody! == .bvar 0 do
          for (ph, hi) in e.ends phases do
            out := out.push #[← under ph (← eachOf hi fun j => do amongOf size fun i => do mkEq (key.beta #[← at_ i]) (key.beta #[e.key.beta #[j]]))]
  return dedupe out

def settleMaps (goal : Expr) : TacticM Expr := do
  let r ← proveBy goal `(tactic| (intros; forget_runs; split_known; first | known | clash | (exfalso; linear) | map_rule_deep))
  return r

/-- A proof of `goal` from `hyps` by what is known for all keys and indexes. -/
structure Proved where
  hyps : Array Expr
  goal : Expr
  /-- Proves `∀ vars, hyps → goal`. -/
  proof : Expr

/-- Forget what the context says about the elements at places that `goal` does not
mention. -/
def forgetOthers (goal : Expr) : TacticM Unit := do
  let own := (collectFVars {} goal).fvarSet
  let outer ← withMainContext getLCtx
  evalTactic (← `(tactic| intros))
  clearFacts fun d => do
    unless outer.contains d.fvarId do return false
    let t ← instantiateMVars d.type
    return (t.find? fun e => e.isAppOf ``GetElem?.getElem? || e.isAppOf ``List.lookup).isSome && (collectFVars {} t).fvarIds.any (!own.contains ·) && (← isProp t)

def mapsProve? (vars hyps : Array Expr) (goal : Expr) (thousands := 40000) (own := true) (deep := false) : TacticM (Option Proved) := do
  let all ← mkForallFVars vars (← hyps.foldrM (mkArrow · ·) goal)
  let proof? ← limited thousands (otherwise := none) do
    let m ← mkFreshExprSyntheticOpaqueMVar all
    let rest ← Tactic.run m.mvarId! <| Tactic.withoutRecover do
      if own then forgetOthers all
      evalTactic (← if deep then `(tactic| (intros; forget_runs; first | known | clash | map_rule_deep)) else `(tactic| (intros; forget_runs; first | known | clash | map_rule)))
    if rest.isEmpty then return some (← instantiateMVars m) else return none
  return proof?.map (⟨hyps, goal, ·⟩)

/-- A proof of `p` from hypotheses that say it, or its parts. -/
partial def fromParts? (p : Expr) : MetaM (Option Expr) := do
  if let some h ← hypothesis? p then return some (mkFVar h)
  let (``And, #[a, b]) := p.getAppFnArgs | return none
  let some x ← fromParts? a | return none
  let some y ← fromParts? b | return none
  return some (mkApp4 (mkConst ``And.intro) a b x y)

/-- Prove what one of `proofs` says from the facts in the context. -/
def useProved (vars : Array Expr) (proofs : Array Proved) (goal : Expr) : TacticM Expr := do
  let m ← mkFreshExprSyntheticOpaqueMVar goal
  let rest ← Tactic.run m.mvarId! do
    evalTactic (← `(tactic| split_known))
    let g ← getMainGoal
    g.withContext do
      for p in proofs do
        unless p.goal == goal do continue
        let mut e := mkAppN p.proof vars
        let mut ok := true
        for h in p.hyps do
          let some h ← fromParts? h | ok := false; break
          e := mkApp e h
        if ok then
          g.assign e
          replaceMainGoal []
          return
      throwError "no such proof"
  unless rest.isEmpty do throwError "open goals"
  instantiateMVars m

/-- Add what is true for all keys of the maps that a loop fills, and for all
elements of the lists that it builds along with them. -/
def Ran.withMaps (r : Ran) (a : At) : TacticM Ran := do
  -- The strongest version of each guess that is still possible comes first.
  let mut left := #[]
  let mut starts := #[]
  for g in ← a.guessMaps do
    let mut g := g
    while !g.isEmpty do
      if let some p ← outside a.states (mapsProve? #[] #[] (g[0]!.replaceFVars a.states a.init)) then
        starts := starts.push p
        break
      g := g[1:].toArray
    unless g.isEmpty do left := left.push g
  let mut proofs := #[]
  -- What follows from itself does so again after another guess was wrong.
  let mut alone : Std.HashMap (Nat × Expr) (Option Proved) := {}
  repeat
    let before := left.map (·[0]!)
    let mut ok := left.map fun _ => true
    proofs := #[]
    for (p, k) in a.next.zipIdx do
      let along ← a.along p
      for i in [0:left.size] do
        if ok[i]! then
          let goal := before[i]!.replaceFVars a.states (a.after p)
          -- Most facts follow from themselves.
          let proof? ← match alone[(k, before[i]!)]? with
            | some proof? => pure proof?
            | none => mapsProve? a.states (a.facts ++ #[before[i]!] ++ along) goal
          alone := alone.insert (k, before[i]!) proof?
          let proof? ← if proof?.isSome then pure proof? else mapsProve? a.states (a.facts ++ before ++ along) goal
          match proof? with
          | some p => proofs := proofs.push p
          | none => ok := ok.set! i false
    if ok.all id then break
    left := (left.zip ok).filterMap fun (g, ok) => if ok then some g else if g.size > 1 then some g[1:].toArray else none
  let facts := left.map (·[0]!)
  if facts.isEmpty then return r
  let says := conj facts
  let I ← forStates r.S a.states says
  let result ← tuple r.results
  let G := mkConst ``True
  let all (goals : Array Expr) (prove : Expr → TacticM Expr) : TacticM Expr := do
    let proofs ← goals.mapM prove
    let mut (all, type) := (proofs.back!, goals.back!)
    for (p, t) in (proofs.zip goals).pop.reverse do
      all := mkApp4 (mkConst ``And.intro) t type p all
      type := mkAnd t type
    return all
  let body ← withFacts a.known fun _ => withFacts says fun _ => do
    let proof ← onPaths (fun e => do return mkAppN (mkConst ``Keeps) #[r.S, r.R, r.C, result, I, G, r.view.beta #[e]])
      (fun x => do
        let args ← outcomeArgs x
        if isOutcome x "next" then withFacts (a.known args) fun _ => all (facts.map (·.replaceFVars a.states args)) fun goal => do
          -- A path that cannot happen has no proofs yet.
          try useProved a.states proofs goal catch _ => settleMaps goal
        else if isOutcome x "done" then withFacts (← mkEq (← tuple args) result) fun _ => return mkConst ``True.intro
        else return mkConst ``True.intro) (r.loop.step.beta a.states)
    mkAppM ``Keeps.next #[proof]
  let pass ← onTuple r.S a.states.size (← mkLambdaFVars a.states body)
  let same ← onTuple r.S a.states.size (← mkLambdaFVars a.states (← withFacts says fun h => return h))
  let start ← outside a.states (all (facts.map (·.replaceFVars a.states a.init)) fun goal => do
    try useProved #[] starts goal catch _ => settleMaps goal)
  let proof := mkAppN (mkConst ``kept) #[r.S, r.R, r.M, r.C, ← tuple a.init, result, I, I, pass, same, r.proof, start]
  let C ← withLocalDeclD `x r.S fun x => mkLambdaFVars #[x] (mkAnd (r.C.beta #[x]) (I.beta #[x]))
  return { r with C, proof, mapped := ← facts.mapM (mkLambdaFVars a.states ·) }

/-- Prove `goal` from what is known when a loop that builds maps ends. -/
def fromMaps (r : Ran) (goal : Expr) (own := false) : TacticM Expr := do
  r.withPass fun a => do
  let mut proofs := #[]
  for p in a.done do
    let some p ← mapsProve? a.states (a.facts ++ (← a.along p)) goal (own := own) (deep := true) | throwError "the maps do not give {goal}"
    proofs := proofs.push p
  let I ← forStates r.S a.states (mkConst ``True)
  let result ← tuple r.results
  let body ← withFacts a.known fun _ => withFacts (mkConst ``True) fun _ =>
    onPaths (fun e => do return mkAppN (mkConst ``Keeps) #[r.S, r.R, r.C, result, I, goal, r.view.beta #[e]])
      (fun e => do
        let args ← outcomeArgs e
        if isOutcome e "next" then withFacts (a.known args) fun _ => return mkConst ``True.intro
        else if isOutcome e "done" then withFacts (← mkEq (← tuple args) result) fun h => do
          let eqs ← equations args r.results
          -- The equation of the tuples says that all results are equal.
          let same ← proveBy (← mkArrow (← inferType h) (conj eqs)) `(tactic| (intro h; simpa only [Prod.mk.injEq] using h))
          withLet (conj eqs) (mkApp same h) fun _ => do
            try useProved a.states proofs goal catch _ => settleMaps goal
        else return mkConst ``True.intro) (r.loop.step.beta a.states)
  let pass ← onTuple r.S a.states.size (← mkLambdaFVars a.states body)
  return mkAppN (mkConst ``alone) #[r.S, r.R, r.M, r.C, ← tuple a.init, result, I, goal, pass, r.proof, mkConst ``True.intro]
where
  /-- Use `known` with the proof `h`. -/
  withLet (known h : Expr) (use : Expr → TacticM Expr) : TacticM Expr := do return mkApp (← withFacts known use) h

/-- What is known of the maps and lists that a loop builds when it is done, with
proofs. It says the same about the results as about the variables. -/
def Ran.returned (r : Ran) : TacticM (Array (Expr × Expr)) := do
  if r.mapped.isEmpty then return #[]
  let goals ← IO.mkRef #[]
  discard <| r.withPass fun a => do
    let always := a.states.zipIdx.filter fun (s, i) => a.next.all fun p => (a.after p)[i]! == s
    let toFirst (e : Expr) := e.replaceFVars (always.map (·.1)) (always.map fun (_, i) => a.init[i]!)
    let open_ (e : Expr) : Bool := a.states.any (e.containsFVar ·.fvarId!)
    for p in a.done do
      let values := p.outcome.getAppArgs
      let flags := flagsOf a.states p
      let here := withoutFlags flags
      let mut ends := #[]
      for e in a.facts do
        if let some (_, s, n) := (here e).bind (·.eq?) then
          if s.isFVar && open_ s && !open_ n then ends := ends.push (s, n)
      -- The index is at the end of what the loop goes through.
      for c in p.conds do
        if let some (``LT.lt, #[_, _, i, n]) := c.not?.map (·.getAppFnArgs) then
          let n := toFirst (ends.foldl (fun n (s, x) => put n s x) n)
          unless open_ n do ends := #[(i, n)] ++ ends
      let facts := (r.mapped.filterMap fun fact => here (toFirst (fact.beta a.states))).map fun fact =>
        ends.foldl (fun fact (i, n) => put fact i n) fact
      -- What the maps have for the keys that the loop looks up at the end.
      let looks ← (dedupe (values.flatMap (argsFirst · #[]))).filterMapM fun e => do
        if e.isAppOfArity ``List.lookup 5 && open_ e.appArg! then return some (e.getArg! 3, ← inferType (e.getArg! 3)) else return none
      let facts := facts ++ looks.flatMap fun (k, α) => facts.filterMap fun fact =>
        if fact.isAppOfArity ``Keys 2 && fact.appFn!.appArg! == α then some (fact.appArg!.beta #[k]) else none
      -- Which keys the maps have that the loop does not return.
      let mut keys : Array (Expr × Expr) := #[]
      for fact in facts do
        if let (``Keys, #[_, .lam _ _ (.forallE _ c body _) _]) := fact.getAppFnArgs then
          let some (_, has, _) := c.eq? | continue
          unless has.isAppOfArity ``Option.isSome 2 && has.appArg!.isAppOfArity ``List.lookup 5 && has.appArg!.appFn!.appArg! == .bvar 0 do continue
          let body := (body.lowerLooseBVars 1 1).replace fun e => if e.isAppOfArity ``And 2 && open_ e.appArg! && !open_ e.appFn!.appArg! then some e.appFn!.appArg! else none
          unless open_ body || values.contains has.appArg!.appArg! do keys := keys.push (has.appArg!.appArg!, body)
      let without (fact : Expr) : Expr := fact.replace fun e => do
        let (_, x, t) ← e.eq?
        guard (t.isConstOf ``Bool.true)
        let look := if x.isAppOfArity ``Option.isSome 2 then x.appArg! else if x.isAppOfArity ``Option.getD 3 then x.getArg! 1 else x
        guard (look.isAppOfArity ``List.lookup 5)
        let (_, body) ← keys.find? (·.1 == look.appArg!)
        return body.instantiate1 (look.getArg! 3)
      for fact in facts do
        let mut fact := without fact
        for (v, x) in values.zip r.results do
          if open_ v then fact := put fact v x
        if open_ fact || !r.results.any (fact.containsFVar ·.fvarId!) then continue
        -- What only one of several ends says.
        let fixed := (values.zip r.results).filter fun (v, _) => v.isConstOf ``Bool.true || v.isConstOf ``Bool.false
        if a.done.size > 1 then for (v, x) in fixed do fact := mkForall `h .default (← mkEq x v) fact
        unless (← goals.get).contains fact do goals.modify (·.push fact)
    return mkConst ``True
  (← goals.get).filterMapM fun goal => limited 60000 (otherwise := none) do return some (goal, ← fromMaps r goal (own := true))

/-- What the results of a loop say about the list that it goes through, with proofs.
Gives the run with more facts if the loop changes a list that it does not return. -/
def Ran.learned (r : Ran) : TacticM (Ran × Array (Expr × Expr)) := do
  if r.search.plain then return (r, #[])
  let out ← IO.mkRef #[]
  let ran ← IO.mkRef r
  discard <| r.withPass fun a => do
    let walks ← a.walks
    let (written, rest) ← a.allWritten
    if let some s := rest[0]? then
      ran.set (← limited 100000 (otherwise := r) (r.withStore a s))
    let (grown, others) ← a.allGrown
    if rest.isEmpty then if let some g := others[0]? then
      ran.set (← limited 100000 (otherwise := r) (r.withGrowth a g))
    let mut all := written ++ grown
    let (r, built) ← { a with ran := ← ran.get }.allBuilt
    ran.set r
    all := all ++ built
    ran.set (← limited 1000000 (otherwise := ← ran.get) do (← ran.get).withMaps { a with ran := ← ran.get })
    if walks.isEmpty then
      all := all ++ (← a.found (held := true))
    else
      all := all ++ (← a.found)
      for w in walks do
        all := all ++ (← limited 100000 (otherwise := #[]) (a.walked w)) ++ (← a.witnesses w)
    if RuleSort.sorting then all := all ++ (← a.counts)
    out.set all
    return mkConst ``True
  discard <| (← ran.get).withPass fun a => do
    let sorts ← a.sorts
    out.modify (· ++ sorts)
    return mkConst ``True
  let r ← ran.get
  return (r, (← out.get) ++ (← r.returned))

/-- Add the facts `more` about the loop variables `ss`, which `pass` proves from `C`. -/
def Ran.withMore (r : Ran) (ss more : Array Expr) (pass : Expr) : TacticM Ran := do
  if more.isEmpty then return r
  let P ← forStates r.S ss (conj more)
  let proof := mkAppN (mkConst ``RuleLoop.more) #[r.S, r.R, r.M, r.C, ← tuple r.loop.init, ← tuple r.results, P, pass, r.proof]
  let C ← withLocalDeclD `x r.S fun x => mkLambdaFVars #[x] (mkAnd (r.C.beta #[x]) (P.beta #[x]))
  return { r with C, proof, fromCalls := ← more.mapM (mkLambdaFVars ss ·) }

/-- The integers among the inputs of the rule. -/
def integers : TacticM (Array Expr) := do
  let mut out := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      if (← instantiateMVars d.type).isConstOf ``Int then out := out.push d.toExpr
  return out

/-- Prove `goal` from one run. The search can be given `more` guesses. -/
def fromOne (hard : Bool) (level : Nat) (r : Ran) (goal : Expr) (more : At → MetaM (Array Expr) := fun _ => return #[]) : TacticM Expr := do
  let inputs ← integers
  r.withPass fun a => do
  let facts ← a.keeps hard ((← a.guesses level inputs goal) ++ (← a.growth) ++ (← more a)) #[] #[(#[], a.init)]
  for p in a.done do
    let known := a.facts ++ facts ++ (← a.along p)
    unless ← closes (← mkForallFVars a.states (← known.foldrM (mkArrow · ·) goal)) (← `(tactic| (intros; forget_runs; library_close))) 100000 do
      unless (← follow hard a.states known #[goal])[0]! do throwError "one loop does not give {goal}"
  let (I, pass) ← a.proveKeeps facts goal
  let first ← outside a.states <| settleFact (conj (facts.map (·.replaceFVars a.states a.init)))
  return mkAppN (mkConst ``alone) #[r.S, r.R, r.M, r.C, ← tuple a.init, ← tuple r.results, I, goal, pass, r.proof, first]

/-- Guesses for a loop that can append one more element at its end: if it is going
to, the list has room for it. -/
def At.room (a : At) : MetaM (Array Expr) := do
  let mut out := #[]
  for p in a.done do
    for v in ← p.outcome.getAppArgs.flatMapM (leaves ·) do
      unless a.states.any fun l => (added? l v).isSome do continue
      for (i, _) in a.moving do
        unless (← inferType i).isConstOf ``Int do continue
        let fits ← mkAppM ``LE.le #[← lengthOf v, i]
        for c in p.conds do
          if a.states.any (c.containsFVar ·.fvarId!) then out := out.push (← mkArrow c fits)
  return out

/-- A list that has an element for each or some of the elements of another list is as
long, or not longer. The code after the loop needs that when it reads the new list. -/
def Ran.short (r : Ran) (facts : Array (Expr × Expr)) : TacticM (Array (Expr × Expr)) := do
  let mut out := #[]
  let added ← (← r.loop.init.flatMapM (leaves ·)).anyM (startsEmpty ·)
  unless added do return out
  for (fact, _) in facts do
    let (``Each, #[_, size, _]) := fact.getAppFnArgs | continue
    unless (← r.results.flatMapM (leaves ·)).any fun x => size.occurs x || x.occurs size do continue
    for n in ← sizes r.loop.inputs do
      unless n.isAppOf ``Nat.cast && n != size do continue
      if out.any fun (p, _) => (p.find? (· == size)).isSome then break
      for goal in #[← mkEq size n, ← mkAppM ``LE.le #[size, n]] do
        if let some proof ← limited 100000 (otherwise := none) (some <$> fromOne false 0 r goal At.room) then
          out := out.push (goal, proof)
          break
  return out

/-- Prove `goal` from what loops say that ran before there was a map, such as one
that counts the elements that are equal to something. -/
def fromBefore (runs : Array Ran) (goal : Expr) : TacticM Expr := do
  let known ← IO.mkRef #[]
  for r in runs do
    unless r.mapped.isEmpty && !r.search.plain do continue
    discard <| r.withPass fun a => do
      let r ← r.withMaps a
      known.set ((← known.get) ++ (← outside a.states r.returned))
      return mkConst ``True
  let known ← known.get
  if known.isEmpty then throwError "nothing new"
  let rec use : List (Expr × Expr) → TacticM Expr
    | [] => settleMaps goal
    | (type, proof) :: rest => return mkApp (← withFacts type fun _ => use rest) proof
  use known.toList

/-- Guesses for two loops that both go on until `goal` has to hold. -/
def guessBoth (level : Nat) (inputs : Array Expr) (a b : At) (goal : Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  let started := (← a.started) ++ (← b.started)
  for (s, _) in a.moving do
    for (t, _) in b.moving do
      let same ← compareTwo s t
      out := out ++ same
      if level != 0 then for h in started do out := out ++ (← same.mapM (mkArrow h ·))
  let moving := a.moving ++ b.moving
  for (x, start) in moving do out := out.push (← mkEq x start)
  let lengths ← sizes (a.ran.loop.inputs ++ b.ran.loop.inputs)
  for (p, g) in ← a.ends goal do
    for (q, g) in ← b.ends g do
      out := out.push g ++ (← atIndex lengths (moving.map (·.1)) g)
      if level != 0 then out := out ++ (← weaker inputs (a.states ++ b.states) (q.conds ++ p.conds) g)
  if level != 0 then
    -- One loop may be at its result already while the other one goes on.
    for (a, b) in [(a, b), (b, a)] do
      for (_, g) in ← b.ends goal do
        for (s, _) in a.moving do
          for r in a.ran.results do
            unless ← isDefEq (← inferType r) (← inferType s) do continue
            let g ← mkArrow (← mkEq s r) g
            out := out.push g ++ (← started.mapM (mkArrow · g))
  return out

/-- Guesses for `b` once `a` has ended. -/
def guessAfter (level : Nat) (inputs : Array Expr) (a b : At) (goal : Expr) : MetaM (Array Expr) := do
  let mut out := #[goal, mkConst ``False] ++ (← b.guesses level inputs goal)
  let vars := b.moving.map (·.1)
  for t in vars do
    for x in a.ran.results ++ b.ran.results do out := out ++ (← compareTwo t x)
  for x in a.ran.results ++ vars do
    if (← inferType x).isConstOf ``Bool then
      for v in [``Bool.true, ``Bool.false] do out := out.push (← mkEq x (mkConst v))
  for p in a.done do
    for x in a.ran.results, v in p.outcome.getAppArgs do
      unless v.hasFVar do out := out.push (← mkEq x v)
  return out

/-- Prove `goal` by following two runs side by side. -/
def fromTwo (hard : Bool) (level : Nat) (r q : Ran) (goal : Expr) : TacticM Expr := do
  let inputs ← integers
  r.withPass fun a => q.withPass fun b => do
  let vars := a.states ++ b.states
  let known := a.facts ++ b.facts
  -- While both loops go on.
  let mut left := dedupe ((← guessBoth level inputs a b goal).filter (!·.isConstOf ``True))
  left := keep left (← follow hard #[] #[] (left.map (·.replaceFVars vars (a.init ++ b.init))))
  repeat
    let before := left
    for p in a.next do
      for p' in b.next do
        left := keep left (← follow hard vars (known ++ before ++ (← a.along p) ++ (← b.along p'))
          (left.map (·.replaceFVars vars (a.after p ++ b.after p'))))
    if left.size == before.size then break
  let I ← prune left
  -- Once one of them has ended.
  let after (a b : At) : TacticM (Array Expr) := do
    let mut entrances := #[]
    for p in a.done do
      for p' in b.next do
        entrances := entrances.push (known ++ I ++ (← a.along p) ++ (← b.along p'), b.after p')
    b.keeps hard (← guessAfter level inputs a b goal) vars entrances
  let (J, K) := (← after a b, ← after b a)
  for p in a.done do
    for p' in b.done do
      unless (← follow hard vars (known ++ I ++ (← a.along p) ++ (← b.along p')) #[goal])[0]! do
        throwError "two loops do not give {goal}"
  let (JT, second) ← outside a.states (b.proveKeeps J goal)
  let (KT, first) ← outside b.states (a.proveKeeps K goal)
  let IT ← withLocalDeclD `x r.S fun x => do
    mkLambdaFVars #[x] ((← mkLambdaFVars a.states (← forStates q.S b.states (conj I))).beta (← fields a.states.size x))
  let (resultA, resultB) := (← tuple r.results, ← tuple q.results)
  let both (x y : Expr) : MetaM Expr := return mkAppN (mkConst ``Both) #[
    r.S, r.R, q.S, q.R, r.C, q.C, resultA, resultB, IT, JT, KT, goal, r.view.beta #[x], q.view.beta #[y]]
  let leaf (x y : Expr) : TacticM Expr := do
    let (xs, ys) := (← outcomeArgs x, ← outcomeArgs y)
    let atA := mkArrow (← mkEq (← tuple xs) resultA)
    match lastName x.getAppFn.constName, lastName y.getAppFn.constName with
    | "next", "next" => settleFact (← mkArrow (a.known xs) (← mkArrow (b.known ys) (conj (I.map (·.replaceFVars vars (xs ++ ys))))))
    | "done", "next" => settleFact (← atA (← mkArrow (b.known ys) (conj (J.map (·.replaceFVars b.states ys)))))
    | "next", "done" => settleFact (← mkArrow (← mkEq (← tuple ys) resultB) (← mkArrow (a.known xs) (conj (K.map (·.replaceFVars a.states xs)))))
    | "done", "done" => settleFact (← atA (← mkArrow (← mkEq (← tuple ys) resultB) goal))
    | _, _ => return mkConst ``True.intro
  let body ← withFacts a.known fun _ => withFacts b.known fun _ => withFacts (conj I) fun _ => do
    let second := q.loop.step.beta b.states
    onPaths (both · second) (fun x => onPaths (both x) (leaf x) second) (r.loop.step.beta a.states)
  let pass ← onTuple r.S a.states.size (← mkLambdaFVars a.states (← onTuple q.S b.states.size (← mkLambdaFVars b.states body)))
  let start ← outside vars <| settleFact (conj (I.map (·.replaceFVars vars (a.init ++ b.init))))
  return mkAppN (mkConst ``together) #[r.S, r.R, q.S, q.R, r.M, q.M, r.C, q.C, ← tuple a.init, resultA, ← tuple b.init, resultB,
    IT, JT, KT, goal, pass, second, first, r.proof, q.proof, start]

/-- Conditions about only the inputs that decide the results of runs. -/
def decisive (rs : Array Ran) (goal : Expr) : TacticM (Array Expr) := do
  let mut out := #[]
  for r in rs do
    out := out ++ (← r.loop.withStates fun ss => do
      let mut out := #[]
      for (p, _) in ← At.ends ⟨r, ss, r.search.paths.map (·.at ss)⟩ goal do
        for c in p.conds do
          let c := c.not?.getD c
          unless ss.any (c.containsFVar ·.fvarId!) do out := out.push c
      return out)
  return dedupe out

/-- Prove `goal` by itself in each case of some conditions. -/
def inCases (conds : List Expr) (goal : Expr) (prove : TacticM Expr) : TacticM Expr := do
  let c :: conds := conds | prove
  let impossible := `(tactic| (exfalso; forget_runs; omega))
  let side (h : Expr) : TacticM Expr := do
    mkLambdaFVars #[h] (← if ← closes goal (← impossible) 5000 then proveBy goal impossible else inCases conds goal prove)
  let dec := (← mkDecide c).appArg!
  return mkAppN (mkConst ``dite [0]) #[goal, c, dec, ← withLocalDeclD `h c side, ← withLocalDeclD `h (mkNot c) side]

/-- Whether `goal` or what is known mentions a search in a string or its parts. -/
def aboutText (goal : Expr) : TacticM Bool := do
  let mut types := #[goal]
  for d in ← getLCtx do types := types.push (← instantiateMVars d.type)
  return types.any fun t => (t.find? fun x => x.isConstOf ``RuleSplit.pieces || x.isConstOf ``RuleSplit.index).isSome

/-- Whether `goal` or what is known mentions a result of strings.EqualFold. -/
def aboutFolds (goal : Expr) : TacticM Bool := do
  let mut types := #[goal]
  for d in ← getLCtx do types := types.push (← instantiateMVars d.type)
  return types.any fun t => (t.find? (·.isConstOf ``RuleFold.folds)).isSome

/-- Whether `goal` or what is known mentions a result of strings.TrimSpace. -/
def aboutTrims (goal : Expr) : TacticM Bool := do
  let mut types := #[goal]
  for d in ← getLCtx do types := types.push (← instantiateMVars d.type)
  return types.any fun t => (t.find? (·.isConstOf ``RuleTrim.trim)).isSome

/-- Whether `goal` or what is known mentions a result that a library knows. -/
def aboutLibraries (goal : Expr) : TacticM Bool := do
  let mut types := #[goal]
  for d in ← getLCtx do types := types.push (← instantiateMVars d.type)
  return types.any usesLibrary
/-- Whether something is known about a sorted list. -/
def aboutSorts (goal : Expr) : TacticM Bool := do
  let mut types := #[goal]
  for d in ← getLCtx do types := types.push (← instantiateMVars d.type)
  return types.any fun t => t.isAppOf ``List.Perm || (t.find? fun x => x.isConst && (`Vergo.Sort).isPrefixOf x.constName!).isSome

/-- Whether `goal` or what is known mentions the text of a number. -/
def aboutNumbers (goal : Expr) : TacticM Bool := do
  let mut types := #[goal]
  for d in ← getLCtx do types := types.push (← instantiateMVars d.type)
  return types.any fun t => (t.find? fun x => x.isApp && lastName (x.getAppFn.constName?.getD .anonymous) == "decimal").isSome

/-- Prove a goal separately for each special result of a loop, such as -1 for an
element that is not there. -/
elab "number_cases" : tactic => do
  let cases ← withMainContext do
    (← getLCtx).decls.toArray.reduceOption.foldlM (init := #[]) fun out d => do
      if d.isImplementationDetail then return out
      let (``Or, #[c, _]) := d.type.getAppFnArgs | return out
      let some (type, x, n) := c.eq? | return out
      if type.isConstOf ``Int && x.isFVar && (number? n).isSome && !out.contains c then return out.push c
      return out
  if cases.size > 4 then return
  for c in cases do
    let c ← withMainContext <| Term.exprToSyntax c
    evalTactic (← `(tactic| all_goals (rcases Decidable.em $c with special | normal <;>
      (try simp only [special, normal, true_or, false_or, true_implies, false_implies, forall_const] at *))))

/-- Whether this says how a text starts, as the model of strings.HasPrefix does. -/
def startsWith (p : Expr) : Bool :=
  let p := match p.eq? with
    | some (_, a, b) => if b.isConstOf ``Bool.true && a.isAppOfArity ``decide 2 then a.getArg! 0 else p
    | none => p
  listsEqual p && p.appFn!.appArg!.getUsedConstants.contains ``List.take

/-- If `goal` can only follow from a contradiction, as where `r >= 1 && r <= 9`
is false because of its first half: what the last conditions about the results
have to contradict, and how that proves the goal. -/
def impossible (runs : Array Ran) (goal : Expr) : TacticM (Array (Expr × (Expr → TacticM Expr))) := do
  let absurd := goal.isConstOf ``False || match goal.eq? with
    | some (_, a, b) => a.isConstOf ``Bool.false && b.isConstOf ``Bool.true || a.isConstOf ``Bool.true && b.isConstOf ``Bool.false
    | none => false
  unless absurd do return #[]
  let results := runs.flatMap (·.results) |>.filter (·.isFVar)
  let mut out := #[]
  for d in (← getLCtx).decls.toArray.reduceOption.reverse do
    if d.isImplementationDetail || out.size == 2 then continue
    let type ← instantiateMVars d.type
    let (p, no) := match type.not? with | some p => (p, true) | none => (type, false)
    unless results.any (p.containsFVar ·.fvarId!) && (← pure (plain p || no && startsWith p) <||> (pure no <&&> aboutLibraries p)) do continue
    let close (h : Expr) : TacticM Expr := mkFalseElim goal (if no then mkApp d.toExpr h else mkApp h d.toExpr)
    out := out.push (if no then p else mkNot p, close)
  return out

/-- Whether a goal says that a text starts with a constant. -/
def startsKnown (goal : Expr) : Bool :=
  match goal.eq? with
  | some (_, a, b) => !b.hasFVar && b.isAppOf ``List.cons && (a.find? (·.isConstOf ``List.take)).isSome && (a.find? (·.isConstOf ``HAppend.hAppend)).isSome
  | none => false

/-- A text with a constant in front starts with it, whatever a loop puts behind. -/
macro "known_start" : tactic => `(tactic| (
  simp only [Int.toNat_natCast, Int.toNat_zero, List.replicate_zero, List.nil_append, List.drop_zero, List.append_assoc,
    List.cons_append, List.length_cons, List.length_nil, Nat.reduceAdd, List.take_succ_cons, List.take_zero] <;>
    fail "the start is not a constant"))

/-- Prove a goal about the results of the runs. Later attempts guess more. The
search stops after `thousands` of heartbeats. -/
partial def conclude (runs : Array Ran) (goal : Expr) (thousands := 900000) (levels := [(false, 0), (false, 1), (true, 1)]) : TacticM Expr := do
  if let some (_, a, b) := goal.eq? then
    if b.isConstOf ``Bool.true && a.isAppOfArity ``decide 2 then
      return mkApp3 (mkConst ``decide_eq_true) (a.getArg! 0) (a.getArg! 1) (← conclude runs (a.getArg! 0) thousands levels)
  let mut attempts : Array (TacticM Expr) := #[settleFact goal]
  if startsKnown goal then attempts := #[proveBy goal `(tactic| known_start)] ++ attempts
  if (← getLCtx).any fun d => !d.isImplementationDetail && d.type.isAppOf ``RuleBuilt.Edge then
    attempts := #[proveBy goal `(tactic| within 200000 => (keep_edges; edge_rule))] ++ attempts
  if (← getLCtx).any fun d => !d.isImplementationDetail && d.type.isArrow && (flag? d.type.bindingDomain!).isSome then
    attempts := attempts.push (proveBy goal `(tactic| (forget_runs; (try subst_vars); refine Classical.byContradiction fun wrong => ?_; split_flags <;> first
      | (exfalso; linear)
      | (loop_facts <;> (repeat' apply And.intro) <;> (try intros)
        <;> first
        | loop_close
        ))))
  for r in runs do if !r.search.plain && r.built then attempts := attempts.push (fromBuilt r goal)
  if runs.any (!·.mapped.isEmpty) then
    attempts := attempts.push (settleMaps goal)
    for r in runs.reverse do unless r.mapped.isEmpty do attempts := attempts.push (fromMaps r goal)
    attempts := attempts.push (fromBefore runs goal)
  if ← aboutText goal then attempts := attempts.push (proveBy goal `(tactic| (forget_runs; search_sizes; plain_sizes; part_facts; text_rule 4)))
  if ← aboutNumbers goal then attempts := attempts.push (proveBy goal `(tactic| (forget_runs; number_rule)))
  if ← aboutLibraries goal then attempts := attempts.push (proveBy goal `(tactic| (forget_runs; library_rule)))
  if ← aboutSorts goal then
    attempts := attempts.push (proveBy goal `(tactic| (forget_runs; number_cases <;> loop_facts <;> (try sort_members) <;> (try sort_places) <;>
      (try (exfalso; linear)) <;> (try each_facts) <;> (try sort_facts) <;> (repeat' apply And.intro) <;> (try intros) <;> loop_close)))
  if ← aboutFolds goal then attempts := attempts.push (proveBy goal `(tactic| (forget_runs; fold_rule)))
  if ← (aboutFolds goal <&&> aboutTrims goal) then
    attempts := attempts.push (proveBy goal `(tactic| (forget_runs; trim_start; (try fold_facts); fold_rule)))
  if ← aboutTrims goal then attempts := attempts.push (proveBy goal `(tactic| (forget_runs; trim_rule)))
  -- Proving each case of a condition about only the inputs by itself keeps it out
  -- of the facts about the loops.
  let split (rs : Array Ran) (prove : TacticM Expr) : TacticM Expr := do inCases (← decisive rs goal).toList goal prove
  -- A pass that is too long to read with all of its conditions is of no use.
  let runs := runs.filter (!·.search.plain)
  let wrong ← impossible runs goal
  for (hard, level) in levels do
    for r in runs.reverse do attempts := attempts.push (split #[r] (fromOne hard level r goal))
    for (p, close) in wrong do
      for r in runs.reverse do attempts := attempts.push (do close (← fromOne hard level r p))
    for h : i in [0:runs.size] do
      for r in runs[:i].toArray.reverse do attempts := attempts.push (split #[r, runs[i]] (fromTwo hard level r runs[i] goal))
  let start ← IO.getNumHeartbeats
  for attempt in attempts do
    -- A true rule that takes longer is rare, and a person is waiting.
    let left := thousands - ((← IO.getNumHeartbeats) - start) / 1000
    if left == 0 then break
    if let some proof ← limited left (otherwise := none) (some <$> attempt) then return proof
  throwError "no proof of {goal}"

/-! ### Evaluating a model -/

macro "split_size" : tactic => `(tactic| (
  (try simp only [List.length_append, List.length_cons, List.length_nil] at *)
  (try simp (discharger := omega) only [RuleSplit.wrap] at *)
  (repeat' split_if) <;> omega))

theorem either_way {α : Type} (c : Prop) [Decidable c] (a b : α) : (c ∧ (if c then a else b) = a) ∨ (¬c ∧ (if c then a else b) = b) := by
  by_cases h : c <;> simp [h]
theorem wraps (x : Int) : ((BitVec.ofInt 64 x).toInt = x ∧ -9223372036854775808 ≤ x ∧ x < 9223372036854775808) ∨
    x < -9223372036854775808 ∨ 9223372036854775808 ≤ x := by
  by_cases h : -9223372036854775808 ≤ x ∧ x < 9223372036854775808
  · exact .inl ⟨RuleSplit.wrap x h, h⟩
  · omega

/-- Close the goal if what is known about sizes and searches cannot be true. This
runs for every branch, and most of them are possible. So it adds what linear
arithmetic needs about each term, and does not split any case itself. -/
elab "sizes_clash" : tactic => do
  evalTactic (← `(tactic| (forget_runs; search_sizes)))
  let mut seen : Std.HashSet Expr := {}
  for _ in [0:4] do
    let terms := (← allTerms).filter fun e => !e.hasLooseBVars && !seen.contains e
    if terms.isEmpty then break
    for e in terms do
      seen := seen.insert e
      let fact? : Option (MetaM Expr) := match e.getAppFnArgs with
        | (``BitVec.toInt, #[_, x]) => match x.getAppFnArgs with
          | (``BitVec.ofInt, #[n, x]) => if n.nat? == some 64 then some (mkAppM ``wraps #[x]) else none
          | _ => none
        | (``ite, #[α, c, dec, a, b]) =>
          if b.isAppOfArity ``RuleSplit.index 2 then some do
            let proof ← mkAppM ``RuleSplit.index_self #[b.getArg! 0, b.getArg! 1]
            let some (_, same, _) := (← inferType proof).eq? | throwError "another theorem"
            unless ← isDefEq same e do return mkAppN (mkConst ``either_way) #[α, c, dec, a, b]
            mkExpectedTypeHint proof (← mkEq e b)
          else if α.isConstOf ``Int || α.isConstOf ``Nat then some (return mkAppN (mkConst ``either_way) #[α, c, dec, a, b])
          else none
        | (``List.length, #[_, l]) => match l.getAppFnArgs with
          | (``List.cons, #[_, x, l]) => some (mkAppM ``List.length_cons #[x, l])
          | (``List.nil, #[α]) => some (mkAppOptM ``List.length_nil #[α])
          | (``HAppend.hAppend, #[_, _, _, _, a, b]) => some (mkAppM ``List.length_append #[a, b])
          | (``List.take, #[_, n, l]) => some (mkAppM ``List.length_take #[n, l])
          | (``List.drop, #[_, n, l]) => some (mkAppM ``List.length_drop #[n, l])
          | _ => none
        | _ => none
      if let some fact := fact? then learn fact
  evalTactic (← `(tactic| linear))

/-- Prove what a pass of the loop in strings.Split does. -/
macro "split_pass " c:term : tactic => `(tactic| (
  intro s i xs m h1 h2 h3 h4 h5
  (try simp only [RuleSplit.index_self])
  rcases RuleSplit.index_cases $c s with ⟨n, e⟩ | ⟨y, e, l, t, d⟩ <;> first
  | exact absurd h5 n
  | (
    simp only [e]
    (try simp (discharger := omega) only [RuleSplit.wrap, List.length_set])
    (try simp only [Int.toNat_natCast, Int.zero_add, Int.toNat_zero, List.drop_zero, List.take_length, List.length_set])
    (try simp only [RuleSplit.toNat_one_add])
    (try simp only [t, d])
    (try simp only [y, and_true] at h5)
    (repeat' split_if) <;> first | (exfalso; linear) | rfl | (congr 1 <;> omega))))

/-- `e` without the names of the models that its definitions are from. Every
function that calls another one has its own copy of that one's model. -/
def nameless (e : Expr) : Expr := e.replace fun
  | .const n us => some (.const (.mkSimple (lastName n)) us)
  | _ => none

/-- Prove that two copies `x` and `y` of a pass do the same. -/
partial def samePass (f g : Expr → MetaM Expr) (x y : Expr) : MetaM Expr := do
  let ((x, s), (y, t)) := (← reduce x, ← reduce y)
  let (some s, some t) := (s, t) | mkExpectedTypeHint (← mkEqRefl (← f x)) (← mkEq (← f x) (← g y))
  let (``ite, #[α, c, dec, a, b]) := s.getAppFnArgs | throwError "cannot compare the passes"
  let (``ite, #[β, d, dec', a', b']) := t.getAppFnArgs | throwError "cannot compare the passes"
  let F ← withLocalDeclD `z α fun z => do mkLambdaFVars #[z] (← f (put x s z))
  let G ← withLocalDeclD `z β fun z => do mkLambdaFVars #[z] (← g (put y t z))
  let type ← inferType (F.beta #[a])
  let same ← mkExpectedTypeHint (← mkEqRefl c) (← mkEq c d)
  return mkAppN (mkConst ``same_ite) #[α, β, type, F, G, c, d, dec, dec', a, b, a', b', same,
    ← samePass f g (put x s a) (put y t a'), ← samePass f g (put x s b) (put y t b')]

/-- The first call to a loop in `e` with the fuel `f`. -/
def loopCall? (f e : Expr) : Option Expr :=
  (argsFirst e #[]).find? fun x =>
    x.isApp && !x.hasLooseBVars && x.appArg! == f && lastName x.getAppFn.constName == "implementation"

/-- Show that the generated `run` does what `Reaches` says. `step` and `run` are
functions of the fuel and the loop variables, and `same s` proves that with
enough fuel the pass from `s` is the one in `r.loop.step`. That one has their first
values in place of the loop variables `fixed`, which never change. -/
def linkRun (r : Ran) (ns : Name) (Step step run last : Expr) (same : Expr → TacticM Expr) (fixed : Array Nat := #[]) : TacticM Expr := do
  let pass ← onTuple r.S r.loop.init.size r.loop.step
  let unfold (ctor : Name) (T : Expr) (after : Expr → Expr → Expr → Expr) : TacticM Expr := do
    let nat := mkConst ``Nat
    let type ← withLocalDeclsDND #[(`b, nat), (`k, nat), (`x, r.S), (`y, T)] fun xs => do
      let #[b, k, x, y] := xs | throwError "no variables"
      let goes ← mkEq (r.view.beta #[step.beta #[b, x]]) (mkApp3 (mkConst ctor) r.S r.R y)
      mkForallFVars xs (← mkArrow goes (← mkEq (run.beta #[b, mkNatSucc k, x]) (after b k y)))
    proveBy type `(tactic| (
      intro b k x y h
      simp only [$(mkIdent (ns ++ `run)):ident]
      revert h
      generalize $(mkIdent (ns ++ `step)) .. = z
      intro h
      cases z <;> first | (cases h; rfl) | exact Out.noConfusion h))
  let onNext ← unfold ``Out.next r.S fun b k y => run.beta #[b, k, y]
  let onDone ← unfold ``Out.done r.R fun _ _ y => last.beta #[y]
  let (start, result) := (← tuple r.loop.init, ← tuple r.results)
  if fixed.isEmpty then
    let sameAll ← withLocalDeclD `x r.S fun x => do mkLambdaFVars #[x] (← same x)
    return mkAppN (mkConst ``link) #[Step, r.S, r.R, r.view, step, pass, run, last, sameAll, onNext, onDone, r.C, start, result, r.proof]
  let count := r.loop.init.size
  -- What a state with the first values in place of these variables is.
  let reset (x : Expr) : MetaM Expr := do
    let xs ← fields count x
    tuple (fixed.foldl (fun xs i => xs.set! i r.loop.init[i]!) xs)
  let kept ← withLocalDeclD `x r.S fun x => do mkLambdaFVars #[x] (← mkEq (← reset x) x)
  let sameAll ← withLocalDeclD `x r.S fun x => do
    withLocalDeclD `h (kept.beta #[x]) fun h' => do
      let does ← withLocalDeclD `z r.S fun z => do
        let now ← withLocalDeclD `b (mkConst ``Nat) fun b => do mkLambdaFVars #[b] (step.beta #[b, z])
        mkLambdaFVars #[z] (mkApp3 (mkConst ``Ends) Step now (pass.beta #[x]))
      let h ← mkCongrArg does h'
      mkLambdaFVars #[x, h'] (← mkEqMP h (← same x))
  let keeps ← withLocalDeclD `x r.S fun x => do
    let after (e : Expr) : MetaM Expr := withLocalDeclD `y r.S fun y => do
      mkForallFVars #[y] (← mkArrow (← mkEq (mkApp r.view e) (mkApp3 (mkConst ``Out.next) r.S r.R y)) (kept.beta #[y]))
    mkLambdaFVars #[x] <| ← onPaths after (fun e => do
      proveBy (← after e) `(tactic| (intro y h; first | exact Out.noConfusion h | (injection h with h; subst h; rfl)))) (pass.beta #[x])
  return mkAppN (mkConst ``link_kept) #[Step, r.S, r.R, r.view, step, pass, run, last, kept, sameAll, keeps, onNext, onDone, r.C, start, result, r.proof,
    ← mkEqRefl start]

/-! ### Loops with a constant number of passes

A loop such as `for i := 0; i < 4; i++` needs no facts: following it pass by pass
gives its result. The counter is a number that is known in each pass, and the
other loop variables can depend on the input. -/

theorem wrap_add (w : Nat) (a b : Int) : BitVec.ofInt w ((BitVec.ofInt w a).toInt + b) = BitVec.ofInt w (a + b) := by
  apply BitVec.eq_of_toInt_eq; simp [BitVec.toInt_ofInt]
theorem wrap_add' (w : Nat) (a b : Int) : BitVec.ofInt w (b + (BitVec.ofInt w a).toInt) = BitVec.ofInt w (b + a) := by
  rw [Int.add_comm, wrap_add, Int.add_comm]

/-- The value of a number or Bool without variables. The kernel checks that it is the same. -/
def literal? (e : Expr) : MetaM (Option Expr) := do
  if e.hasFVar || e.hasMVar || e.hasLooseBVars || (number? e).isSome || e.isConstOf ``Bool.true || e.isConstOf ``Bool.false then return none
  let type ← whnfR (← inferType e)
  try
    let v ← match type with
      | .const ``Int _ => pure (toExpr (← unsafe evalExpr Int type e))
      | .const ``Nat _ => pure (toExpr (← unsafe evalExpr Nat type e))
      | .const ``Bool _ => pure (toExpr (← unsafe evalExpr Bool type e))
      | _ => return none
    return if (Kernel.isDefEqGuarded (← getEnv) {} e v) then some v else none
  catch _ => return none

/-- `e` with the values of its parts that have no variables. It stays the same by
evaluation. -/
partial def literals (e : Expr) : MetaM Expr := do
  if !e.isApp || e.hasLooseBVars then return e
  if let some v ← literal? e then return v
  if (number? e).isSome then return e
  let args ← e.getAppArgs.mapM literals
  return mkAppN e.getAppFn args

/-- The inputs that are known to be a constant, with proofs. -/
def knownInputs : MetaM (Array (Expr × Expr × Expr)) := do
  (← getLCtx).foldlM (init := #[]) fun out d => do
    if d.isImplementationDetail then return out
    let type ← instantiateMVars d.type
    let same? := match type.eq? with
      | some (_, x, v) => some (x, v)
      | none => match type.not?.map (fun p : Expr => p.getAppFnArgs) with
        | some (``Ne, #[_, x, v]) => some (x, v)
        | _ => none
    let some (x, v) := same? | return out
    unless x.isFVar && (number? v).isSome do return out
    let h ← if type.isAppOf ``Not then mkAppM ``Decidable.of_not_not #[d.toExpr] else pure d.toExpr
    return out.push (x, v, h)

/-- What simplifies a value in a loop with a constant number of passes. -/
def unrollLemmas : Array Name := #[``wrap_add, ``wrap_add', ``List.length_cons, ``List.length_nil, ``List.length_set, ``List.length_append,
  ``List.length_replicate, ``List.getElem?_cons_zero, ``List.getElem?_cons_succ, ``List.getElem?_nil, ``Option.getD_some, ``Option.getD_none,
  ``List.set_cons_zero, ``List.set_cons_succ, ``List.set_nil, ``List.replicate_succ, ``List.replicate_zero, ``List.nil_append, ``List.cons_append,
  ``List.append_nil, ``BitVec.ofInt_toInt]

/-- A simpler form of a value, and a proof that they are equal unless the kernel sees it. -/
def simpler? (inputs : Array (Expr × Expr × Expr)) (e : Expr) : MetaM (Expr × Option Expr) := do
  let mut now := e
  let mut proof : Option Expr := none
  let add (proof : Option Expr) (h : Expr) : MetaM (Option Expr) := match proof with
    | some p => some <$> mkEqTrans p h
    | none => return some h
  for (x, v, h) in inputs do
    if now.containsFVar x.fvarId! then
      let f ← withLocalDeclD `x (← inferType x) fun z => mkLambdaFVars #[z] (now.replaceFVar x z)
      let next := now.replaceFVar x v
      proof ← add proof (← mkExpectedTypeHint (← mkCongrArg f h) (← mkEq now next))
      now := next
  now ← literals now
  -- Only lists and sums that wrap around need more.
  if (now.find? fun x => x.isAppOfArity ``BitVec.ofInt 2 || x.isAppOf ``List.length || x.isAppOf ``GetElem?.getElem? || x.isAppOf ``List.set ||
      x.isAppOf ``HAppend.hAppend || x.isAppOf ``List.replicate).isSome then
    let thms ← unrollLemmas.foldlM (init := ({} : SimpTheorems)) (·.addConst ·)
    let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let (r, _) ← simp now ctx (simprocs := #[← Simp.getSimprocs])
    if let some h := r.proof? then proof ← add proof (← mkExpectedTypeHint h (← mkEq now r.expr))
    now ← literals r.expr
  if let some h := proof then return (now, some (← mkExpectedTypeHint h (← mkEq e now)))
  return (now, none)

/-- Replace each of `xs` by a simpler form, with a proof about the tuples. -/
def simplerTuple (inputs : Array (Expr × Expr × Expr)) (xs : Array Expr) : MetaM (Array Expr × Option Expr) := do
  let mut now := xs
  let mut proof : Option Expr := none
  for i in [0:xs.size] do
    let (y, h?) ← simpler? inputs now[i]!
    if let some h := h? then
      let f ← withLocalDeclD `x (← inferType y) fun z => do mkLambdaFVars #[z] (← tuple (now.set! i z))
      let h ← mkExpectedTypeHint (← mkCongrArg f h) (← mkEq (← tuple now) (← tuple (now.set! i y)))
      proof ← match proof with
        | some p => some <$> mkEqTrans p h
        | none => pure (some h)
    now := now.set! i y
  return (now, proof)

/-- Whether a condition of the pass is decided by the values that loop variables have now. -/
def countsUp (pass : Expr) (init : Array Expr) : Bool :=
  (body pass |>.find? fun e => e.isAppOfArity ``ite 5 && (e.getArg! 1).hasLooseBVars && !((e.getArg! 1).instantiateRev init).hasFVar).isSome
where body : Expr → Expr | .lam _ _ b _ => body b | e => e

/-- How many passes `unroll` follows, and between how many cases it distinguishes. -/
def mostPasses : Nat := 64
def mostCases : Nat := 12

/-- A case at the end of `unroll`: the goal and the results with the proof that the loop gets to them. -/
structure Unrolled where
  goal : MVarId
  results : Array Expr
  proof : Expr

/-- Prove `T` by following the loop pass by pass, if it ends soon by itself. The
cases that are left get the results of the loop. -/
partial def unroll (T S R view M C : Expr) (pass : Expr) (init : Array Expr) : TacticM (Option (Expr × Array Unrolled)) := do
  unless countsUp pass init do return none
  let passes ← IO.mkRef 0
  let cases ← IO.mkRef 1
  let ended ← IO.mkRef #[]
  let trivial_ := mkConst ``True.intro
  -- `before` has the loop variables of the passes so far with what each one does,
  -- and `same` proves that the pass from `now`, which is `first`, is `e`.
  let rec through (now : Array Expr) (before : List (Array Expr × Expr)) (first same e : Expr) : TacticM Expr := do
    let (e, stuck) ← reduce e
    if let some s := stuck then
      let (``ite, #[α, c, dec, a, b]) := s.getAppFnArgs | throwError "another call"
      let take (branch : Expr) (lemm : Name) (h : Expr) : TacticM Expr := do
        let step := mkAppN (mkConst lemm [1]) #[c, dec, h, α, a, b]
        let f ← withLocalDeclD `z α fun z => mkLambdaFVars #[z] (put e s z)
        let next := put e s branch
        let step ← mkExpectedTypeHint (← mkCongrArg f step) (← mkEq e next)
        through now before first (← mkEqTrans (← mkExpectedTypeHint same (← mkEq first e)) step) next
      let inputs ← knownInputs
      let (value, proof?) ← simpler? inputs (mkApp2 (mkConst ``Decidable.decide) c dec)
      let known (v : Name) (lemm : Name) : MetaM Expr := do
        let h := (← proof?.mapM pure).getD (← mkEqRefl (mkConst v))
        return mkApp3 (mkConst lemm) c dec (← mkExpectedTypeHint h (← mkEq (mkApp2 (mkConst ``Decidable.decide) c dec) (mkConst v)))
      if value.isConstOf ``Bool.true then return ← take a ``if_pos (← known ``Bool.true ``of_decide_eq_true)
      if value.isConstOf ``Bool.false then return ← take b ``if_neg (← known ``Bool.false ``of_decide_eq_false)
      let c' ← literals (← openParts (← openAll c))
      let linear? (p : Expr) : TacticM (Option Expr) := limited 2000 (otherwise := none) do
        some <$> proveBy p `(tactic| (forget_runs; omega))
      if let some h ← linear? c' then return ← take a ``if_pos h
      if let some h ← linear? (mkNot c') then return ← take b ``if_neg h
      if (← cases.get) ≥ mostCases then throwError "too many cases"
      cases.modify (· + 1)
      return mkAppN (mkConst ``dite [0]) #[T, c, dec,
        ← withLocalDeclD `h c' fun h => do mkLambdaFVars #[h] (← take a ``if_pos h),
        ← withLocalDeclD `h (mkNot c') fun h => do mkLambdaFVars #[h] (← take b ``if_neg h)]
    unless isOutcome e "next" || isOutcome e "done" do throwError "it may panic"
    let ends := isOutcome e "done"
    let args ← outcomeArgs e
    let (args', proof?) ← simplerTuple (← knownInputs) args
    let ctor := mkApp2 (mkConst (if ends then ``Out.done else ``Out.next)) S R
    let does ← mkExpectedTypeHint (← mkCongrArg view same) (← mkEq (mkApp M (← tuple now)) (mkApp ctor (← tuple args)))
    let does ← match proof? with
      | some h => mkEqTrans does (← mkCongrArg ctor h)
      | none => mkExpectedTypeHint does (← mkEq (mkApp M (← tuple now)) (mkApp ctor (← tuple args')))
    unless ends do
      if (← passes.get) ≥ mostPasses then throwError "too many passes"
      passes.modify (· + 1)
      let next := pass.beta args'
      return ← through args' ((now, does) :: before) next (← mkEqRefl next) next
    let r ← tuple args'
    let mut proof := mkAppN (mkConst ``Reaches.done) #[S, R, M, C, r, ← tuple now, trivial_, does]
    let mut after ← tuple now
    for (s, does) in before do
      let s ← tuple s
      proof := mkAppN (mkConst ``Reaches.next) #[S, R, M, C, r, s, after, trivial_, does, proof]
      after := s
    let goal ← mkFreshExprSyntheticOpaqueMVar T
    ended.modify (·.push ⟨goal.mvarId!, args', proof⟩)
    return goal
  limited 200000 (otherwise := none) do
    let first := pass.beta init
    let all ← through init [] first (← mkEqRefl first) first
    return some (all, ← ended.get)

/-- The code in `e` and that of the loops it runs, for their inputs. -/
partial def allCode (e : Expr) : MetaM (Array Expr) := do
  let e ← openAll e
  let mut out := #[e]
  for x in argsFirst e #[] do
    let .const n _ := x.getAppFn | continue
    unless (← loops n) && !(← knowsResult n) do continue
    for p in ← allPaths x do
      out := out ++ p.conds
      let (_, some s) ← reduce p.outcome | continue
      unless lastName s.getAppFn.constName == "run" do continue
      let types ← ctorTypes ((← inferType s).getAppFn.constName ++ `next)
      let inputs := s.getAppArgs[:s.getAppNumArgs - types.size - 1].toArray
      let pass ← withLocalDeclsDND (types.mapIdx fun i t => (Name.mkSimple s!"s{i}", t)) fun ss => do
        mkLambdaFVars ss (← openAll (mkAppN (mkConst (s.getAppFn.constName.getPrefix ++ `step)) (inputs ++ ss)))
      out := out ++ (← allCode pass)
  return out

/-- Prove `T` by evaluating `e`, which may use the fuel `f`. The rest of the
proof gets a value `v`, a proof of `Ends (fun f => e) v` and the loops that ran. -/
partial def evaluate (f T e : Expr) (runs : Array Ran) (use : Expr → Expr → Array Ran → TacticM Expr) :
    TacticM Expr := do
  let type ← inferType e
  let (e, stuck) ← reduce (← openParts (← reduce e).1)
  let some s := stuck | do
    if e.containsFVar f.fvarId! then throwError "cannot evaluate {e}"
    use e (mkApp2 (mkConst ``Ends.const) type e) runs
  let part ← inferType s
  let rest ← withLocalDeclD `z part fun z => mkLambdaFVars #[z, f] (put e s z)
  let onFuel (x : Expr) : TacticM Expr := mkLambdaFVars #[f] x
  let (``ite, #[α, c, dec, a, b]) := s.getAppFnArgs | do
    RuleSort.withNames (← codeOf s) do
    ranLoop s part runs fun r runs =>
      evaluate f T (put e s r.value) runs fun v p runs => do
        use v (mkAppN (mkConst ``Ends.step) #[part, type, ← onFuel s, r.value, rest, v, r.ends, p]) runs
  let decided (branch : Expr) (lemm : Name) (h : Expr) : TacticM Expr := do
    evaluate f T (put e s branch) runs fun v p runs => do
      let same := mkAppN (mkConst lemm [1]) #[c, dec, h, α, a, b]
      use v (mkAppN (mkConst ``Ends.swap) #[part, type, ← onFuel s, ← onFuel branch, rest, v, ← onFuel same, p]) runs
  -- Constants often decide a condition in a function that another one calls.
  unless c.hasFVar || c.hasMVar do
    match (← withAtLeastTransparency .default (whnf dec)).getAppFnArgs with
    | (``Decidable.isTrue, #[_, h]) => return ← decided a ``if_pos h
    | (``Decidable.isFalse, #[_, h]) => return ← decided b ``if_neg h
    | _ => pure ()
  let side (branch : Expr) (lemm : Name) (h : Expr) : TacticM Expr := do
    -- The result of a call can be a constant.
    if let some (_, x, y) := (← inferType h).eq? then
      if x.isConstOf ``Bool.false && y.isConstOf ``Bool.true then
        return ← mkLambdaFVars #[h] (← mkFalseElim T (mkApp (mkConst ``Bool.false_ne_true) h))
    let searched := (← inferType h).find? (fun x => x.isConstOf ``RuleSplit.index || x.isConstOf ``List.count || x.isAppOfArity ``Min.min 4) |>.isSome
    let impossible := if searched then `(tactic| sizes_clash) else `(tactic| (forget_runs; omega))
    if ← closes (mkConst ``False) (← impossible) 5000 then
      return ← mkLambdaFVars #[h] (← mkFalseElim T (← proveBy (mkConst ``False) impossible))
    mkLambdaFVars #[h] (← decided branch lemm h)
  RuleSort.withNames #[← openAll c] do
  let c' ← openParts (← openAll c)
  return mkAppN (mkConst ``dite [0]) #[T, c, dec, ← withLocalDeclD `h c' (side a ``if_pos),
    ← withLocalDeclD `h (mkNot c') (side b ``if_neg)]
where
  /-- What `s`, a call of a generated `run`, starts with and what it does in a pass. -/
  codeOf (s : Expr) : TacticM (Array Expr) := do
    let ns := s.getAppFn.constName.getPrefix
    unless (← getEnv).contains (ns ++ `step) do return #[s]
    let slots := (← ctorTypes ((← inferType s).getAppFn.constName ++ `next)).size
    let args := s.getAppArgs
    if slots == 0 || args.size < slots + 1 then return #[s]
    let init := args[args.size - slots:].toArray
    withLocalDeclsDND (← init.mapIdxM fun i e => return (Name.mkSimple s!"s{i}", ← inferType e)) fun ss => do
      let pass ← openAll (mkAppN (mkConst (ns ++ `step)) (args[:args.size - slots - 1].toArray ++ ss))
      return (← init.mapM (openAll ·)).push (pass.abstract ss)
  /-- Prove `T` with what is known after the loop `s`, a call of a generated `run`. -/
  ranLoop (s Step : Expr) (runs : Array Ran) (use : Ran → Array Ran → TacticM Expr) : TacticM Expr := do
    let sizes ← groupSizes s.getAppArgs
    sizes.foldr (init := ranLoop' s Step runs use) fun (type, proof) rest => do
      return .app (← withLocalDeclD `size type fun h => do mkLambdaFVars #[h] (← rest)) proof
  /-- How long the lists are that the loop starts with, if they are from unknown
  code or from a map that another loop has filled, with proofs. -/
  groupSizes (args : Array Expr) : TacticM (Array (Expr × Expr)) := do
    let mut out := #[]
    for e in dedupe ((← args.mapM (openAll ·)).flatMap (argsFirst · #[])) do
      if !e.hasLooseBVars && RuleArithmetic.isAnswerList e then
        for (type, proof) in ← RuleArithmetic.answerListFacts e do
          unless (← getLCtx).any (fun d => d.type == type) do out := out.push (type, proof)
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let (``Keys, #[_, P]) := (← instantiateMVars d.type).getAppFnArgs | continue
      let .lam _ _ (.app (.app (.app (.app (.const ``LE.le _) _) _) small) _) _ := P | continue
      -- `((m.lookup k).getD []).length` for every key `k`
      let (``List.length, #[_, group]) := small.appArg!.getAppFnArgs | continue
      let (``Option.getD, #[_, look, _]) := group.getAppFnArgs | continue
      unless look.isAppOfArity ``List.lookup 5 && look.getArg! 3 == .bvar 0 do continue
      for e in dedupe ((← args.mapM (openAll ·)).flatMap (argsFirst · #[])) do
        unless e.isAppOfArity ``List.lookup 5 && e.getArg! 4 == look.getArg! 4 && !e.hasLooseBVars do continue
        let type := P.beta #[e.getArg! 3]
        unless out.any (·.1 == type) do out := out.push (type, mkApp d.toExpr (e.getArg! 3))
    return out
  ranLoop' (s Step : Expr) (runs : Array Ran) (use : Ran → Array Ran → TacticM Expr) : TacticM Expr := do
    if ← knowsResult s.getAppFn.constName then
      let some r ← knownResult s | throwError "the input may be too large"
      let mut known := r.accepts.toArray.map (`fits, ·)
      for (result, size) in RuleText.resultSizes do
        if let some e := r.value.find? (fun e => e.isAppOf result && !e.hasLooseBVars) then
          known := known.push (`size, mkAppN (mkConst size) e.getAppArgs)
      let always := s.getAppFn.constName.getPrefix ++ `known
      if (← getEnv).contains always then known := known.push (`size, mkAppN (mkConst always) (← s.getAppArgs.pop.mapM (openAll ·)))
      let rec withKnown (left : List (Name × Expr)) : TacticM Expr := do
        let (name, proof) :: left := left | use r runs
        return .app (← withLocalDeclD name (← inferType proof) fun h => do mkLambdaFVars #[h] (← withKnown left)) proof
      return ← withKnown known.toList
    if lastName s.getAppFn.constName == "implementation" then return ← anyResult s Step runs use
    -- Opening a pass of this loop would open Go's tables.
    if let some r ← trimLoop s Step then
      let size := mkApp (mkConst ``RuleTrim.trim_le) (← openAll s.getAppArgs[0]!)
      return .app (← withLocalDeclD `size (← inferType size) fun h => do mkLambdaFVars #[h] (← use r runs)) size
    let (ns, ctors) := (s.getAppFn.constName.getPrefix, Step.getAppFn.constName)
    let (given, returned) := (← ctorTypes (ctors ++ `next), ← ctorTypes (ctors ++ `done))
    -- Each field of a struct is a loop variable or result of its own.
    let (types, results) := (← leafTypes given, ← leafTypes returned)
    let (args, slots) := (s.getAppArgs, types.size)
    if slots == 0 then throwError "no loop variables"
    let inputs := args[:args.size - given.size - 1].toArray
    let sorted := (← RuleSort.named).map (·.2)
    let init ← args[args.size - given.size:].toArray.flatMapM fun x => do leaves (← openParts (← openAll x))
    let stepAt (ss : Array Expr) : MetaM Expr := return mkAppN (mkConst (ns ++ `step)) (inputs ++ (← fromLeaves given ss))
    let pass ← withLocalDeclsDND (types.mapIdx fun i t => (Name.mkSimple s!"s{i}", t)) fun ss => do
      mkLambdaFVars ss (← openParts (← openAll (← stepAt ss)))
    if let some r ← splitLoop s Step inputs init types results pass then
      let (c, k, t) := (r.results[0]!.getArg! 0, r.results[0]!.getArg! 1, r.results[0]!.appArg!)
      let sizes := if k.isAppOf ``List.count then mkApp2 (mkConst ``RuleSplit.all_sizes) c t else mkApp3 (mkConst ``RuleSplit.some_sizes) c k t
      return .app (← withLocalDeclD `sizes (← inferType sizes) fun h => do mkLambdaFVars #[h] (← use r runs)) sizes
    if let some r ← foldLoop s Step then return ← use r runs
    -- The size of a list that the loop changes, or that it reads from a struct, may
    -- not be the size of any input.
    let held ← (← args[args.size - given.size:].toArray.filterM fun x => do isRecord (← whnfR (← inferType x))).flatMapM fun x => do
      (← leaves (← openParts (← openAll x))).filterM fun x => return (← whnfR (← inferType x)).isAppOf ``List && !inputs.contains x
    let sized := inputs.filter (· != f) ++ sorted.filter (fun l => pass.containsFVar l.fvarId!) ++
      if (pass.find? (·.isConstOf ``List.set)).isSome then init.filter fun x => (number? x).isNone
      else held ++ init.filter (fun x => RuleArithmetic.isAnswerList x || RuleText.fromLibrary (x.getAppFn.constName?.getD .anonymous))
    let fixed ← fixedLists pass init (ctors ++ `next)
    let pass ← if fixed.isEmpty then pure pass else lambdaTelescope pass fun ss e => do
      mkLambdaFVars ss (e.replaceFVars (fixed.map (ss[·]!)) (fixed.map (init[·]!)))
    withoutCalls pass runs #[] fun pass same runs calls => do
    if let some r := runs.find? fun r => r.loop.step == pass && r.loop.init == init then return ← use r runs
    -- A loop that never makes a call that panics is done at such a place at the latest.
    let stops := (← getLCtx).decls.toArray.reduceOption.filter (·.userName == `stops) |>.map (·.toExpr)
    let l : Loop := ⟨sized ++ stops, init, pass⟩
    let stepOf ← withLocalDeclD `x (← product types) fun x => do mkLambdaFVars #[f, x] (← stepAt (← fields slots x))
    let runOf ← withLocalDeclsDND #[(`k, mkConst ``Nat), (`x, ← product types)] fun xs => do
      mkLambdaFVars (#[f] ++ xs) (mkAppN s.getAppFn (inputs ++ #[xs[0]!] ++ (← fromLeaves given (← fields slots xs[1]!))))
    let lastOf ← withLocalDeclD `r (← product results) fun r => do
      mkLambdaFVars #[r] (mkAppN (mkConst (ctors ++ `done)) (← fromLeaves returned (← fields results.size r)))
    -- The same call has the same results.
    let short := nameless pass
    if let some r := runs.find? fun r => r.loop.init == init && nameless r.loop.step == short then
      let r? ← limited 100000 (otherwise := none) do
        let view ← viewOf Step r.S r.R
        let M ← withLocalDeclD `s r.S fun s => do mkLambdaFVars #[s] (view.beta #[pass.beta (← fields slots s)])
        let same' ← withLocalDeclD `s r.S fun x => do
          let ss ← fields slots x
          mkLambdaFVars #[x] (← samePass (fun e => return r.view.beta #[e]) (fun e => return view.beta #[e]) (r.loop.step.beta ss) (pass.beta ss))
        let proof := mkAppN (mkConst ``Reaches.same) #[r.S, r.R, r.M, M, same', r.C, ← tuple r.results, ← tuple init, r.proof]
        let r := { r with loop := l, M, view, proof, value := mkAppN (mkConst (ctors ++ `done)) (← fromLeaves returned r.results) }
        return some { r with ends := ← linkRun r ns Step stepOf runOf lastOf same fixed }
      if let some r := r? then return ← use r runs
    let quick ← anyResults
    if !quick then
      let (S, R) := (← product types, ← product results)
      let view ← viewOf Step S R
      let M ← withLocalDeclD `s S fun s => do mkLambdaFVars #[s] (view.beta #[pass.beta (← fields slots s)])
      let C ← withLocalDeclD `s S fun s => mkLambdaFVars #[s] (mkConst ``True)
      if let some (all, cases) ← unroll T S R view M C pass init then
        for c in cases do
          c.goal.withContext do
            let r : Ran := { loop := l, search := default, S, R, M, C, view, proof := c.proof, results := c.results
                             value := mkAppN (mkConst (ctors ++ `done)) (← fromLeaves returned c.results), ends := default }
            c.goal.assign (← use { r with ends := ← linkRun r ns Step stepOf runOf lastOf same fixed } runs)
        return ← instantiateMVars all
    let search ← if ← pure quick <||> l.long then analyzePlain l else analyzeAny l (types.any isMapType)
    let (S, R) := (← product types, ← product results)
    let view ← viewOf Step S R
    let M ← withLocalDeclD `s S fun s => do mkLambdaFVars #[s] (view.beta #[pass.beta (← fields slots s)])
    let start ← tuple init
    let (C, ended) ← proveEnds l S R view M search
    let reaches (r : Expr) := mkAppN (mkConst ``Reaches) #[S, R, M, C, r, start]
    let known ← withLocalDeclsDND (results.mapIdx fun i t => (Name.mkSimple s!"r{i}", t)) fun rs => do
      withLocalDeclD `h (reaches (← tuple rs)) fun h => do
        let r : Ran := { loop := l, search, S, R, M, C, view, proof := h, results := rs
                         value := mkAppN (mkConst (ctors ++ `done)) (← fromLeaves returned rs), ends := default }
        let r := { r with ends := ← linkRun r ns Step stepOf runOf lastOf same fixed }
        if quick then return ← mkLambdaFVars (rs.push h) (← use r runs)
        let r ← if search.plain then pure r else r.withBack
        let r ← afterCalls { r with calls, unproved := runs.flatMap (·.unproved) }
        let (r, facts) ← r.learned
        let facts := facts ++ (← r.short facts)
        let rec learning (facts : List (Expr × Expr)) : TacticM Expr := do
          let (type, proof) :: facts := facts | use r (runs.push r)
          if let (``Exists, #[α, P]) := type.getAppFnArgs then
            let rest ← withLocalDeclD `place α fun j => withLocalDeclD `seen (P.beta #[j]) fun h => do mkLambdaFVars #[j, h] (← learning facts)
            return mkAppN (mkConst ``Exists.elim [1]) #[α, P, T, proof, rest]
          return .app (← withLocalDeclD `seen type fun h => do mkLambdaFVars #[h] (← learning facts)) proof
        mkLambdaFVars (rs.push h) (← learning facts.toList)
    let elim ← withLocalDeclD `r R fun r => withLocalDeclD `h (reaches r) fun h => do
      mkLambdaFVars #[r, h] (known.beta ((← fields results.size r).push h))
    let relation ← withLocalDeclD `r R fun r => mkLambdaFVars #[r] (reaches r)
    return mkAppN (mkConst ``Exists.elim [1]) #[R, relation, T, ended, elim]
  /-- The loop variables that never change and hold a list that is known, such as
  the parts of a string, if a pass calls a function with a part of that list. What
  the list is says that the function accepts it. -/
  fixedLists (pass : Expr) (init : Array Expr) (next : Name) : TacticM (Array Nat) := lambdaTelescope pass fun ss e => do
    let env ← getEnv
    let mut out := #[]
    for h : i in [0:init.size] do
      let some x := ss[i]? | continue
      unless RuleText.knownList (init[i].getAppFn.constName?.getD .anonymous) do continue
      let changes := e.find? fun e => e.isAppOf next && e.getAppNumArgs == ss.size && e.getArg! i != x
      if changes.isSome || (e.find? (·.isAppOf next)).isNone then continue
      let used := e.find? fun e => e.isApp && e.containsFVar x.fvarId! && match e.getAppFn with
        | .const n _ => lastName n == "implementation" && env.contains (result n)
        | _ => false
      if used.isSome then out := out.push i
    return out
  /-- Go on with any results of the call `s`. That it ends is a new goal. -/
  anyResult (s Step : Expr) (runs : Array Ran) (use : Ran → Array Ran → TacticM Expr) : TacticM Expr := do
    let done := Step.getAppFn.constName ++ `done
    let types ← ctorTypes done
    let R ← product types
    let statement (rs : Array Expr) : TacticM Expr :=
      return mkApp3 (mkConst ``Ends) Step (← mkLambdaFVars #[f] s) (mkAppN (mkConst done) rs)
    let relation ← withLocalDeclD `r R fun r => do mkLambdaFVars #[r] (← statement (← fields types.size r))
    let ended ← outside #[f] <| mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``Exists [1]) R relation)
    pushGoal ended.mvarId!
    let known ← withLocalDeclsDND (types.mapIdx fun i t => (Name.mkSimple s!"r{i}", t)) fun rs => do
      withLocalDeclD `h (← statement rs) fun h => do
        mkLambdaFVars (rs.push h) (← use { (default : Ran) with value := mkAppN (mkConst done) rs, ends := h } runs)
    let elim ← withLocalDeclD `r R fun r => withLocalDeclD `h (relation.beta #[r]) fun h => do
      mkLambdaFVars #[r, h] (known.beta ((← fields types.size r).push h))
    return mkAppN (mkConst ``Exists.elim [1]) #[R, relation, T, ended, elim]
  /-- A proof of `p` that is one of the hypotheses. -/
  assumed? (p : Expr) : TacticM (Option Expr) := do
    return (← getLCtx).decls.toArray.reduceOption.findSome? fun d => if !d.isImplementationDetail && d.type == p then some d.toExpr else none
  /-- What the input of `call` has to be for the function not to panic, and the
  theorem that says so. -/
  refuses? (call : Expr) : TacticM (Option (Expr × Expr)) := do
    let n := call.getAppFn.constName.getPrefix ++ `refuses
    unless (← getEnv).contains n && call.getAppNumArgs ≥ 2 && call.appArg! == f do return none
    let known := mkAppN (mkConst n) (← call.getAppArgs.pop.mapM (openAll ·))
    let .forallE _ no _ _ ← inferType known | return none
    let some range := no.not? | return none
    return some (range, known)
  /-- What the function that `s` calls returns, if a theorem says it. -/
  knownResult (s : Expr) : TacticM (Option Ran) := do
    let args := s.getAppArgs
    unless args.size ≥ 2 && args.back! == f do return none
    if let some (range, known) ← refuses? s then
      if let some no ← assumed? (mkNot range) then
        let known := mkApp known no
        let .forallE _ most _ _ ← inferType known | return none
        let whole := mkApp known (← proveBy most `(tactic| (forget_runs; omega)))
        let .forallE _ _ (.forallE _ _ same _) _ ← inferType whole | return none
        let some (_, _, value) := same.eq? | return none
        return some { (default : Ran) with value, ends := ← mkAppOptM ``Ends.enough #[none, ← mkLambdaFVars #[f] s, value, none, whole] }
    let known := mkAppN (mkConst (result s.getAppFn.constName)) (← args.pop.mapM (openAll ·))
    let .forallE _ range _ _ ← inferType known | return none
    limited 50000 (otherwise := none) do
      let small ← proveBy range `(tactic| (forget_runs; first
        | library_fits
        | omega
        | ((try simp only [List.length_append, List.length_cons, List.length_nil]); (try element_ranges); omega)
        | ((try value_sizes); (repeat' split); all_goals first
          | library_fits
          | omega
          | (simp only [List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega))))
      let whole := mkApp known small
      let .forallE _ _ (.forallE _ _ same _) _ ← inferType whole | return none
      let some (_, _, value) := same.eq? | return none
      let ends ← mkAppOptM ``Ends.enough #[none, ← mkLambdaFVars #[f] s, value, none, whole]
      let (value, ends) ← simpler value ends
      let accepts := if RuleText.fromLibrary (range.getAppFn.constName?.getD .anonymous) then some small else none
      return some { (default : Ran) with value, ends, accepts }
  /-- A pass can call a function that panics for some input that the loop is never
  done with. So if the input of `call` may be one, prove `T` for both cases. -/
  refusal (call : Expr) (prove : TacticM Expr) : TacticM (Option Expr) := do
    let some (range, _) ← refuses? call | return none
    let some (_, place) := RuleText.refusals.find? (some ·.1 == range.getAppFn.constName?) | return none
    if (← assumed? range).isSome || (← assumed? (mkNot range)).isSome || (← knownResult call).isSome then return none
    let yes ← withLocalDeclD `fits range fun h => do mkLambdaFVars #[h] (← prove)
    let no ← withLocalDeclD `refused (mkNot range) fun h => do
      let found := mkAppN (mkConst place) (range.getAppArgs.push h)
      let .forallE _ most _ _ ← inferType found | throwError "another theorem"
      let found := mkApp found (← proveBy most `(tactic| (forget_runs; omega)))
      let (``Exists, #[α, P]) := (← inferType found).getAppFnArgs | throwError "another theorem"
      let rest ← withLocalDeclD `stops α fun i => do
        withLocalDeclD `seen (P.beta #[i]) fun h => do
          let rec each (h : Expr) : TacticM Expr := do
            let some (a, b) := (← inferType h).and? | prove
            let first ← withLocalDeclD `seen a fun x => do
              withLocalDeclD `seen b fun y => do mkLambdaFVars #[x, y] (← each y)
            return mkAppN first #[mkApp3 (mkConst ``And.left) a b h, mkApp3 (mkConst ``And.right) a b h]
          mkLambdaFVars #[i, h] (← each h)
      mkLambdaFVars #[h] (mkAppN (mkConst ``Exists.elim [1]) #[α, P, T, found, rest])
    return some (mkAppN (mkConst ``Or.elim) #[range, mkNot range, T, mkApp (mkConst ``Classical.em) range, yes, no])
  /-- Make the result of a function simpler, if its input allows it. -/
  simpler (value ends : Expr) : TacticM (Expr × Expr) := do
    let env ← getEnv
    let known := RuleText.simplerResults.filter env.contains
    if known.isEmpty then return (value, ends)
    let thms ← known.foldlM (init := ({} : SimpTheorems)) (·.addConst ·)
    let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let (r, _) ← simp value ctx
    let some same := r.proof? | return (r.expr, ends)
    return (r.expr, ← mkEqMP (← mkCongrArg (← inferType ends).appFn! same) ends)
  /-- What the loops of strings.EqualFold return for an ASCII constant, if the
  generated `run` called by `s` consists of them. -/
  foldLoop (s Step : Expr) : TacticM (Option Ran) := do
    let (ns, ctors) := (s.getAppFn.constName.getPrefix, Step.getAppFn.constName)
    let (types, results) := (← ctorTypes (ctors ++ `next), ← ctorTypes (ctors ++ `done))
    let args := s.getAppArgs
    unless types.size == 9 && args.size == 13 do return none
    let (inputs, init) := (args[:3].toArray, args[4:].toArray)
    unless inputs[2]! == f && args[3]! == f && results.size == 1 do return none
    unless results[0]!.isConstOf ``Bool do return none
    limited 100000 (otherwise := none) do
      let some (value, ends) ← RuleFold.foldResult? (ns ++ `run) ctors inputs[0]! (← openAll inputs[1]!) (← init.mapM (openAll ·)) | return none
      return some { (default : Ran) with value := mkApp (mkConst (ctors ++ `done)) value, ends }
  /-- What strings.TrimSpace returns, if the generated `run` called by `s` is its loop. -/
  trimLoop (s Step : Expr) : TacticM (Option Ran) := do
    let (ns, ctors) := (s.getAppFn.constName.getPrefix, Step.getAppFn.constName)
    let types ← ctorTypes (ctors ++ `next)
    let args := s.getAppArgs
    unless types.size == 6 && args.size == 9 && args[1]! == f && args[2]! == f do return none
    let short (goal : Expr) : TacticM (Option Expr) := limited 50000 (otherwise := none) do
      some <$> proveBy goal `(tactic| (forget_runs; first
        | exact RuleTrim.element_le (by assumption) (by decide) _
        | ((try simp only [List.length_append, List.length_cons, List.length_nil]); omega)
        | (part_facts; omega)
        | (value_sizes; omega)))
    let some (value, ends) ← RuleTrim.trimResult? (ns ++ `run) (← openAll args[0]!) (← args[3:].toArray.mapM (openAll ·)) short | return none
    return some { (default : Ran) with value := mkApp (mkConst (ctors ++ `done)) value, ends }
  /-- The result of `e` and the proof of `Ends (fun f => e) result`, if `e` does
  nothing but call strings.EqualFold and strings.TrimSpace or write numbers. -/
  foldOnly (e : Expr) : TacticM (Option (Expr × Expr)) := do
    let type ← inferType e
    -- A result that depends on the input, such as one that may be a panic.
    if !e.containsFVar f.fvarId! then return some (e, mkApp2 (mkConst ``Ends.const) type e)
    let (e, stuck) ← reduce (← openParts (← reduce e).1)
    let some s := stuck | return if e.containsFVar f.fvarId! then none else some (e, mkApp2 (mkConst ``Ends.const) type e)
    let numbers ← knowsResult s.getAppFn.constName
    unless numbers || lastName s.getAppFn.constName == "run" do return none
    let part ← inferType s
    let some r ← if numbers then knownResult s else foldLoop s part <||> trimLoop s part | return none
    let some (v, p) ← foldOnly (put e s r.value) | return none
    let rest ← withLocalDeclD `z part fun z => mkLambdaFVars #[z, f] (put e s z)
    return some (v, mkAppN (mkConst ``Ends.step) #[part, type, ← mkLambdaFVars #[f] s, r.value, rest, v, r.ends, p])
  /-- What the loop of strings.Split returns, if `s` runs it. -/
  splitLoop (s Step : Expr) (inputs init types results : Array Expr) (pass : Expr) : TacticM (Option Ran) := do
    let text := mkConst ``RuleSplit.Text
    let list := mkApp (mkConst ``List [0]) text
    let int := mkConst ``Int
    unless types.size == 4 && results.size == 1 do return none
    unless ← (types.zip #[text, int, list, int]).allM fun (a, b) => isDefEq a b do return none
    unless ← isDefEq results[0]! list do return none
    let some search := pass.find? (·.isAppOfArity ``RuleSplit.index 2) | return none
    let c := search.appArg!
    if c.hasLooseBVars then return none
    let init' ← init.mapM (openAll ·)
    let (``List.replicate, #[_, room, _]) := init'[2]!.getAppFnArgs | return none
    let (t, limit) := (init'[0]!, init'[3]!)
    let (ns, ctors) := (s.getAppFn.constName.getPrefix, Step.getAppFn.constName)
    let (S, R) := (← product types, ← product results)
    let view ← viewOf Step S R
    let M ← withLocalDeclD `s S fun s => do mkLambdaFVars #[s] (view.beta #[pass.beta (← fields 4 s)])
    let stx (e : Expr) : TacticM Term := Term.exprToSyntax e
    let (p, c', next, done) := (← stx pass, ← stx c, ← stx (mkConst (ctors ++ `next)), ← stx (mkConst (ctors ++ `done)))
    let prove (goal : Term) (t : TacticM Syntax) : TacticM Expr := do
      proveBy (← instantiateMVars (← Core.betaReduce (← instantiateMVars (← Term.elabTermEnsuringType goal (mkSort 0))))) t
    let more ← prove (← `(∀ (s : RuleSplit.Text) (i : Nat) (xs : List RuleSplit.Text) (m : Int),
        (s.length : Int) < 4611686018427387904 → (i : Int) < m → m < 4611686018427387904 → i < xs.length → $c' ∈ s →
        $p s (i : Int) xs m = $next (RuleSplit.after $c' s) ((i + 1 : Nat) : Int) (xs.set i (RuleSplit.before $c' s)) m))
      `(tactic| split_pass $c')
    let last ← prove (← `(∀ (s : RuleSplit.Text) (i : Nat) (xs : List RuleSplit.Text) (m : Int),
        (s.length : Int) < 4611686018427387904 → (i : Int) ≤ m → m < 4611686018427387904 → i < xs.length → ¬ ((i : Int) < m ∧ $c' ∈ s) →
        $p s (i : Int) xs m = $done ((xs.set i s).take (i + 1))))
      `(tactic| split_pass $c')
    let viewed (h : Expr) : TacticM Expr := do
      forallTelescope (← inferType h) fun xs _ => do mkLambdaFVars xs (← mkCongrArg view (mkAppN h xs))
    let count ← mkAppM ``List.count #[c, t]
    let length ← mkAppM ``List.length #[t]
    -- The number of parts is limited by a constant or by the separators.
    let mut limits := #[(count, count)]
    for x in argsFirst limit #[] do
      if let some k := x.int? then
        if 1 < k && k ≤ 32 then limits := limits.push (← mkAppM ``min #[toExpr (k.toNat - 1), length], toExpr (k.toNat - 1))
    for (m, k) in limits do
      let r? ← limited 100000 (otherwise := none) do
        let short ← proveBy (← mkAppM ``LT.lt #[← mkAppOptM ``Nat.cast #[int, none, length], toExpr (4611686018427387904 : Int)])
          `(tactic| split_size)
        let fact (goal : Expr) : TacticM Expr := do
          let most := mkApp2 (mkConst ``RuleSplit.count_le) c t
          return mkApp (← proveBy (← mkArrow (← inferType most) goal) `(tactic| (intro most; split_size))) most
        let small ← fact (← mkAppM ``LE.le #[m, length])
        let hr ← fact (← mkEq room (← mkAppM ``HAdd.hAdd #[m, toExpr 1]))
        let hl ← fact (← mkEq limit (← mkAppOptM ``Nat.cast #[int, none, m]))
        let parts := mkApp3 (mkConst ``RuleSplit.pieces) c k t
        let hp ← if m == k then mkEqRefl parts else pure (mkApp3 (mkConst ``RuleSplit.pieces_min) c k t)
        let proof := mkAppN (mkConst ``split_runs) #[c, M, ← viewed more, ← viewed last, t, m, room, limit, parts, short, small, hr, hl, hp]
        let l : Loop := ⟨inputs.filter (· != f), init, pass⟩
        let C ← withLocalDeclD `s S fun s => mkLambdaFVars #[s] (mkConst ``True)
        let r : Ran := { loop := l, search := default, S, R, M, C, view, proof, results := #[parts]
                         value := mkApp (mkConst (ctors ++ `done)) parts, ends := default }
        let step ← withLocalDeclD `x S fun x => do
          mkLambdaFVars #[f, x] (mkAppN (mkConst (ns ++ `step)) (inputs ++ (← fields 4 x)))
        let run ← withLocalDeclsDND #[(`k, mkConst ``Nat), (`x, S)] fun xs => do
          mkLambdaFVars (#[f] ++ xs) (mkAppN s.getAppFn (inputs ++ #[xs[0]!] ++ (← fields 4 xs[1]!)))
        let last ← withLocalDeclD `r R fun r => mkLambdaFVars #[r] (mkApp (mkConst (ctors ++ `done)) r)
        let same (s : Expr) : TacticM Expr := do mkAppM ``Ends.const #[pass.beta (← fields 4 s)]
        return some { r with ends := ← linkRun r ns Step step run last same }
      if r?.isSome then return r?
    return none
  /-- Replace the calls in a pass by their results. The rest of the proof also
  gets a proof for each state that the pass is the same with enough fuel. -/
  withoutCalls (pass : Expr) (runs : Array Ran) (calls : Array Called)
      (use : Expr → (Expr → TacticM Expr) → Array Ran → Array Called → TacticM Expr) : TacticM Expr := do
    let at_ (e s : Expr) : TacticM Expr := return e.beta (← fields e.getNumHeadLambdas s)
    -- `call` returns `v` in every pass, as `p` proves. All are functions of the loop variables.
    let replaced (call v p : Expr) (runs : Array Ran) (calls : Array Called) : TacticM Expr := do
      let without (z : Expr → Expr) : TacticM Expr := lambdaTelescope pass fun ss e =>
        mkLambdaFVars ss (put e (call.beta ss) (z (mkAppN v ss)).headBeta)
      withoutCalls (← without id) runs calls fun pass' same runs calls => do
        use pass' (fun s => do
          let now ← at_ call s
          let α ← inferType now
          let rest ← withLocalDeclD `z α fun z => do mkLambdaFVars #[z, f] (← at_ (← without fun _ => z) s)
          return mkAppN (mkConst ``Ends.step) #[α, ← inferType (← at_ pass s), ← mkLambdaFVars #[f] now, ← at_ v s, rest,
            ← at_ pass' s, ← at_ p s, ← same s]) runs calls
    let always (e : Expr) : TacticM Expr := lambdaTelescope pass fun ss _ => mkLambdaFVars ss e
    if let some call := loopCall? f pass then
      if let some r ← refusal call (withoutCalls pass runs calls use) then return r
      return ← evaluate f T call runs fun v p runs => do replaced (← always call) (← always v) (← always p) runs calls
    unless pass.containsFVar f.fvarId! do
      return ← use pass (fun s => do mkAppM ``Ends.const #[← at_ pass s]) runs calls
    -- A call can take the result of another one, which is known by now.
    let known ← lambdaTelescope pass fun ss e => do
      if (loopCall? f e).isSome then return pass
      mkLambdaFVars ss <| ← Meta.transform e (post := fun e => do
        unless e.isHeadBetaTarget || lastName (e.getAppFn.constName?.getD .anonymous) matches "bind" | "bindOr" do return .done e
        let (e', stuck) ← reduce e
        return if stuck.isNone && e' != e then .visit e' else .done e)
    if known != pass then return ← withoutCalls known runs calls use
    -- The call depends on the pass.
    let folded ← lambdaTelescope pass fun ss e => do
      let some call := loopCall? f e | return none
      let some (v, p) ← foldOnly call | return none
      return some (← mkLambdaFVars ss call, ← mkLambdaFVars ss v, ← mkLambdaFVars ss p)
    if let some (call, v, p) := folded then return ← replaced call v p runs calls
    let (call, general, inputs) ← lambdaTelescope pass fun ss e => do
      let some call := loopCall? f e | throwError "cannot evaluate a call in a pass"
      let args := call.getAppArgs
      let changes := args.map fun a => ss.any (a.containsFVar ·.fvarId!)
      let inputs := (args.zip changes).filterMap fun (a, c) => if c then some a else none
      let general ← withLocalDeclsDND (← inputs.mapIdxM fun i a => return (Name.mkSimple s!"a{i}", ← inferType a)) fun xs => do
        let mut args := args
        let mut next := 0
        for i in [0:args.size] do
          if changes[i]! then
            args := args.set! i xs[next]!
            next := next + 1
        mkLambdaFVars xs (mkAppN call.getAppFn args)
      return (← mkLambdaFVars ss call, general, ← inputs.mapM (mkLambdaFVars ss ·))
    let returns (c : Called) (runs : Array Ran) : TacticM Expr := do
      let onStates (g : Expr → TacticM Expr) : TacticM Expr := lambdaTelescope pass fun ss _ => do
        mkLambdaFVars ss (← g (← tuple (inputs.map (·.beta ss))))
      let v ← onStates fun a => return c.result.beta #[a]
      let p ← onStates (called runs c)
      replaced call v p runs (if calls.any (·.call == c.call) then calls else calls.push c)
    if let some c := (calls ++ runs.flatMap (·.calls)).find? (·.call == general) then return ← returns c runs
    let count := general.getNumHeadLambdas
    let (A, Result) ← lambdaTelescope general fun xs e => return (← product (← xs.mapM (inferType ·)), ← inferType e)
    let done := Result.getAppFn.constName ++ `done
    let types ← ctorTypes done
    let R ← product types
    let result (r : Expr) : MetaM Expr := return mkAppN (mkConst done) (← fields types.size r)
    -- `Ends (fun f => general a) (result r)`
    let statement (a r : Expr) : MetaM Expr := do
      return mkApp3 (mkConst ``Ends) Result (← mkLambdaFVars #[f] (general.beta (← fields count a))) (← result r)
    -- Every function that calls another one has its own copy of that one's model.
    -- If two copies agree, one name for their results is enough.
    for c in runs.flatMap (·.calls) do
      if ← sameCode c.call general then
        let proof? ← limited 100000 (otherwise := none) <| some <$> lambdaTelescope general fun xs e => do
          let a ← tuple xs
          let x := mkApp c.fn a
          let goal ← statement a x
          onTuple A count <| ← mkLambdaFVars xs <| ← evaluate f goal (c.call.beta xs) #[] fun v p runs => do
            evaluate f goal e runs fun w q runs => do
              unless isOutcome v "done" && isOutcome w "done" do throwError "the call may panic"
              let agree ← conclude runs (← mkEq (← tuple v.getAppArgs) (← tuple w.getAppArgs)) 100000 [(false, 0)]
              let same ← mkEqTrans (← resultIs c a v p) agree
              let motive ← withLocalDeclD `z R fun z => do mkLambdaFVars #[z] (← statement a z)
              mkEqMPR (← mkCongrArg motive same) q
        if let some proof := proof? then
          let value ← withLocalDeclD `a A fun a => do mkLambdaFVars #[a] (← result (mkApp c.fn a))
          return ← returns ⟨general, c.fn, value, proof⟩ runs
    let builds := count == 0 && ((← ctorTypes (Result.getAppFn.constName ++ `next)).any isMapType)
    -- A function that returns a text from its input and joins none, such as one that
    -- trims it, often returns a part of it. That it is not longer helps to use it.
    let sizes ← if builds then pure #[] else callSizes general types
    -- With `builds`, also give what is known about the results.
    -- With `guarded`, only for inputs whose length an int can hold.
    let guard (guarded : Bool) (xs : Array Expr) : MetaM (Option Expr) := do
      unless guarded do return none
      let lists ← xs.filterM fun x => return (← instantiateMVars (← inferType x)).isAppOf ``List
      return some <| conj <| ← lists.mapM fun x => do
        mkAppM ``LE.le #[← mkAppOptM ``Nat.cast #[mkConst ``Int, none, ← mkAppM ``List.length #[x]], toExpr (9223372036854775807 : Int)]
    let known (builds : Bool) (sizes : Array (Nat × Nat)) (guarded := false) : TacticM (Expr × Expr) := do
      -- That is found on the way.
      let told ← if builds then some <$> mkFreshExprMVar (← mkArrow A (← mkArrow R (mkSort 0))) else pure none
      let P ← withLocalDeclD `a A fun a => withLocalDeclD `r R fun r => do
        let ends ← statement a r
        if !sizes.isEmpty || guarded then
          let says ← if sizes.isEmpty then pure ends else pure (mkAnd ends (← sizesOf sizes (← fields count a) (← fields types.size r)))
          return ← mkLambdaFVars #[a, r] (← match ← guard guarded (← fields count a) with | some g => mkArrow g says | none => pure says)
        mkLambdaFVars #[a, r] (match told with | some t => mkAnd ends (mkApp2 t a r) | none => ends)
      let outer ← getLCtx
      let all ← lambdaTelescope general fun xs e => do
        let guard ← guard guarded xs
        let P := P.beta #[← tuple xs]
        let P ← if guard.isNone then pure P else lambdaTelescope P fun r p => mkLambdaFVars r p.bindingBody!
        let goal := mkApp2 (mkConst ``Exists [1]) R P
        let whenever (proof : TacticM Expr) : TacticM Expr := do
          let some guard := guard | proof
          let some limit ← synthInstance? (← mkAppM ``Inhabited #[R]) | throwError "no result"
          return mkAppN (mkConst ``results_if) #[guard, R, limit, P, ← withLocalDeclD `fits guard fun h => do mkLambdaFVars #[h] (← proof)]
        onTuple A count <| ← mkLambdaFVars xs <| ← whenever <| evaluate f goal e #[] fun v p runs => do
          unless isOutcome v "done" do return ← mkFalseElim goal (← conclude runs (mkConst ``False) 100000)
          let (r, values) := (← tuple v.getAppArgs, v.getAppArgs)
          if !sizes.isEmpty then
            let says ← sizesOf sizes xs values
            let proof ← conclude runs says 60000 [(false, 0), (false, 1)]
            return mkAppN (mkConst ``Exists.intro [1]) #[R, P, r, mkApp4 (mkConst ``And.intro) (← statement (← tuple xs) r) says p proof]
          let some t := told | return mkAppN (mkConst ``Exists.intro [1]) #[R, P, r, p]
          unless ← t.mvarId!.isAssigned do
            let mut says := #[]
            for d in ← getLCtx do
              if d.isImplementationDetail || outer.contains d.fvarId || d.type.isAppOf ``Reaches then continue
              if (collectFVars {} d.type).fvarIds.all (fun x => outer.contains x || values.contains (.fvar x)) && (← isProp d.type) then
                if values.any (d.type.containsFVar ·.fvarId!) then says := says.push d.type
            t.mvarId!.assign <| ← withLocalDeclD `a A fun a => withLocalDeclD `r R fun x => do
              mkLambdaFVars #[a, x] ((conj says).replaceFVars values (← fields types.size x))
          let says ← openTuples ((← instantiateMVars t).beta #[← tuple xs, r])
          let proof ← match ← fromParts? says with
            | some h => pure h
            | none => settleMaps says
          return mkAppN (mkConst ``Exists.intro [1]) #[R, P, r, mkApp4 (mkConst ``And.intro) (← statement (← tuple xs) r) says p proof]
      let (all, P) := (← instantiateMVars all, ← instantiateMVars P)
      if P.hasExprMVar then throwError "the call may panic"
      return (all, P)
    let use_ (builds : Bool) (sizes : Array (Nat × Nat)) (guarded : Bool) (all P : Expr) : TacticM Expr := do
      let F ← mkArrow A R
      let spec (g : Expr) : MetaM Expr := withLocalDeclD `a A fun a => do mkForallFVars #[a] (P.beta #[a, mkApp g a])
      let rest ← withLocalDeclD `result F fun g => do
        withLocalDeclD `vergo_calls (← spec g) fun h => do
          let value ← withLocalDeclD `a A fun a => do mkLambdaFVars #[a] (← result (mkApp g a))
          let part (left : Name) : TacticM Expr := withLocalDeclD `a A fun a => do
            let some guard ← guard guarded (← fields count a) | mkLambdaFVars #[a] (← mkAppM left #[mkApp h a])
            withLocalDeclD `fits guard fun k => do mkLambdaFVars #[a, k] (← mkAppM left #[mkApp2 h a k])
          let body ← if !sizes.isEmpty then
              let small ← part ``And.right
              pure (.app (← withLocalDeclD `vergo_sizes (← inferType small) fun k => do
                mkLambdaFVars #[k] (← returns ⟨general, g, value, ← part ``And.left⟩ runs)) small)
            else if !builds then returns ⟨general, g, value, h⟩ runs else do
            let ends ← withLocalDeclD `a A fun a => do mkLambdaFVars #[a] (← mkAppM ``And.left #[mkApp h a])
            withParts (← mkAppM ``And.right #[mkApp h (← tuple #[])]) (returns ⟨general, g, value, ends⟩ runs)
          mkLambdaFVars #[g, h] body
      let relation ← withLocalDeclD `g F fun g => do mkLambdaFVars #[g] (← spec g)
      return mkAppN (mkConst ``Exists.elim [1]) #[F, relation, T, mkAppN (mkConst ``results) #[A, R, P, all], rest]
    let saved ← saveState
    if builds then
      try
        let (all, P) ← known true #[]
        return ← use_ true #[] false all P
      catch _ => saved.restore
    -- A longer list may let a calculation with its length wrap.
    let lists ← lambdaTelescope general fun xs _ => xs.anyM fun x => return (← instantiateMVars (← inferType x)).isAppOf ``List
    let ways := (if sizes.isEmpty then #[#[]] else #[sizes, #[]]).flatMap fun sizes => if lists then #[(sizes, false), (sizes, true)] else #[(sizes, false)]
    for (sizes, guarded) in ways do
      let found? ← try some <$> known false sizes guarded catch _ => saved.restore; pure none
      if let some (all, P) := found? then return ← use_ false sizes guarded all P
    throwError "the call may panic"
  /-- Which texts that the call returns may not be longer than which of its inputs. -/
  callSizes (general : Expr) (types : Array Expr) : TacticM (Array (Nat × Nat)) := lambdaTelescope general fun xs e => do
    let text := mkApp (mkConst ``List [0]) (mkApp (mkConst ``BitVec) (mkNatLit 8))
    let texts (ts : Array Expr) : MetaM (Array Nat) := (Array.range ts.size).filterM fun i => withReducible (isDefEq ts[i]! text)
    let given ← texts (← xs.mapM (inferType ·))
    unless given.size == 1 do return #[]
    let joins ← (← allCode e).anyM fun c => return (c.find? fun x => x.isConstOf ``HAppend.hAppend || x.isConstOf ``List.replicate).isSome
    if joins then return #[]
    return (← texts types).map (·, given[0]!)
  sizesOf (sizes : Array (Nat × Nat)) (inputs results : Array Expr) : MetaM Expr :=
    return conj (← sizes.mapM fun (i, j) => do mkAppM ``LE.le #[← mkAppM ``List.length #[results[i]!], ← mkAppM ``List.length #[inputs[j]!]])
  /-- Add the parts of the fact that `h` proves. -/
  withParts (h : Expr) (use : TacticM Expr) : TacticM Expr := do
    let type ← openTuples (← instantiateMVars (← inferType h))
    if let (``And, #[a, b]) := type.getAppFnArgs then
      return ← withParts (mkApp3 (mkConst ``And.left) a b h) (withParts (mkApp3 (mkConst ``And.right) a b h) use)
    if type.isConstOf ``True then return ← use
    return .app (← withLocalDeclD `seen type fun h => do mkLambdaFVars #[h] (← use)) h
  /-- Find the paths through a pass that the results of its calls rule out. -/
  afterCalls (r : Ran) : TacticM Ran := r.loop.withStates fun ss => do
    if r.calls.isEmpty then return r
    let a : At := ⟨r, ss, ← feasible ss (r.search.paths.map (·.at ss)) fun c => !ss.any (c.containsFVar ·.fvarId!)⟩
    let resultOf (e : Expr) : Option (Called × Expr) := do
      let x ← e.find? fun x => x.isApp && !x.hasLooseBVars && r.calls.any (isResult x)
      return (← r.calls.find? (isResult x), x)
    let mut open_ : Array (Array Expr) := #[]
    for p in a.paths do
      for i in [0:p.conds.size] do
        let conds := p.conds[:i + 1].toArray
        if (resultOf conds.back!).isSome && !open_.contains conds then open_ := open_.push conds
    -- A statement about the pass, with the facts about the variables that it uses.
    let statement (conds : Array Expr) : TacticM Expr := do
      let about (vars : Array Expr) (e : Expr) := vars.filter (e.containsFVar ·.fvarId!)
      let e ← conds.foldrM (mkArrow · ·) (mkConst ``False)
      let others := about ss e |>.foldl (fun left x => left.erase x) ss
      let facts := r.search.facts.map (·.beta ss) |>.filter fun e => (about others e).isEmpty && !(about ss e).isEmpty
      let e ← facts.foldrM (mkArrow · ·) e
      mkForallFVars (about ss e) e
    -- Whether the slower attempt can help: it compares strings or structs, and
    -- the call reads what else the conditions are about.
    let related (conds : Array Expr) : TacticM Bool := do
      let some (c, x) := resultOf conds.back! | return false
      let own := collectFVars {} c.call |>.fvarIds.filter (· != f.fvarId!)
      let plain (t : Expr) := (t.find? fun e => e.isConst && !(e.constName! matches ``Int | ``Nat | ``Bool | ``List | ``Prod)).isNone
      if ← ((own.map Expr.fvar).push x.appArg!).allM fun e => return plain (← instantiateMVars (← inferType e)) then return false
      if conds.pop.any fun e => (resultOf e).isSome then return true
      if (resultOf (put conds.back! x (mkConst ``True))).isSome then return true
      return (conds.pop.push x.appArg!).any fun e => own.any e.containsFVar
    let mut found := #[]
    let mut proofs := #[]
    let mut unproved := r.unproved
    for levels in [[(false, 0), (false, 1)], [(true, 1)]] do
      for conds in open_ do
        let (before, last) := (conds.pop, conds.back!)
        let opposite ← match last.not?, last.getAppFnArgs with
          | some c, _ => pure c
          | none, (``Ne, #[_, a, b]) => mkEq a b
          | _, _ => pure (mkNot last)
        -- Skip what follows an impossible condition and the opposite of an impossible one.
        if found.any fun (cs, _) => cs == conds[:cs.size].toArray || (cs.pop == before && (cs.back! == mkNot last || last == mkNot cs.back!)) then continue
        if levels.any (·.1) && !(← related conds) then continue
        -- Another loop with the same calls can have the same conditions.
        let tried ← statement conds
        if r.unproved.contains tried then continue
        let proof? ← limited 300000 (otherwise := none) <| some <$> withFacts a.known fun _ =>
          under before.toList opposite (settleCalls levels resultOf ·)
        if let some proof := proof? then
          found := found.push (conds, ← before.foldrM (mkArrow · ·) opposite)
          proofs := proofs.push proof
        else if levels.any (·.1) || !(← related conds) then unproved := unproved.push tried
    let facts := found.map (·.2)
    let r := { r with unproved }
    if facts.isEmpty then return r
    let body ← withFacts a.known fun h => do
      let ps := proofs.map fun p => (mkApp p h).headBeta
      let mut all := ps.back!
      let mut type := facts.back!
      for (p, t) in (ps.zip facts).pop.reverse do
        all := mkApp4 (mkConst ``And.intro) t type p all
        type := mkAnd t type
      return all
    r.withMore ss facts (← onTuple r.S ss.size (← mkLambdaFVars ss body))
  /-- Prove `goal` from `conds`. -/
  under (conds : List Expr) (goal : Expr) (prove : Expr → TacticM Expr) : TacticM Expr := do
    let c :: conds := conds | prove goal
    withFacts c fun _ => under conds goal prove
  isResult (x : Expr) (c : Called) : Bool := x.isApp && x.appFn! == c.fn
  /-- Whether two calls run the same code, apart from the names of the models. -/
  sameCode (a b : Expr) : TacticM Bool := do
    let code (e : Expr) : TacticM (Array Expr) := lambdaTelescope e fun _ e => do
      let ns := e.getAppFn.constName.getPrefix
      let bodies ← [`entry, `step].toArray.filterMapM fun n => do
        return ((← getEnv).find? (ns ++ n)).bind (·.value?) |>.map nameless
      return bodies
    return (← code a) == (← code b)
  /-- The proof that the call `c` with the arguments `a` ends. -/
  called (runs : Array Ran) (c : Called) (a : Expr) : TacticM Expr := do
    let proof := mkApp c.ends a
    let type ← openTuples (← instantiateMVars (← inferType proof)).headBeta
    if type.isArrow then return mkApp proof (← conclude runs type.bindingDomain! 100000 [(false, 0)])
    return proof
  /-- A proof that the call `c` with the arguments `a` gives the results in `v`,
  from the proof `p` that evaluating it ends with `v`. -/
  resultIs (c : Called) (a v p : Expr) : TacticM Expr := do
    let call := c.call.beta (← fields c.call.getNumHeadLambdas a)
    let same := mkAppN (mkConst ``Ends.unique) #[← inferType v, ← mkLambdaFVars #[f] call, c.result.beta #[a], v, ← called #[] c a, p]
    let equal ← proveBy (← mkArrow (← mkEq (c.result.beta #[a]) v) (← mkEq (mkApp c.fn a) (← tuple v.getAppArgs)))
      `(tactic| (intro h; injection h <;> (first | assumption | (apply Prod.ext <;> assumption))))
    return mkApp equal same
  /-- Prove `goal` from what the calls in it do. -/
  settleCalls (levels : List (Bool × Nat)) (resultOf : Expr → Option (Called × Expr)) (goal : Expr) (runs : Array Ran := #[]) : TacticM Expr := do
    let some (c, x) := resultOf goal | conclude runs goal 300000 levels
    let call := c.call.beta (← fields c.call.getNumHeadLambdas x.appArg!)
    evaluate f goal call runs fun v p runs => do
      unless isOutcome v "done" do throwError "the call may panic"
      let motive ← withLocalDeclD `z (← inferType x) fun z => do mkLambdaFVars #[z] (← openTuples (put goal x z))
      let proof ← settleCalls levels resultOf (← openTuples (motive.beta #[← tuple v.getAppArgs])) runs
      mkEqMPR (← mkCongrArg motive (← resultIs c x.appArg! v p)) proof

/-- The maps that loops go through, each with the value that a loop has in place
of a key past the end. -/
def visitedMaps (code : Array Expr) : MetaM (Array (Expr × Expr)) := do
  let found ← IO.mkRef #[]
  for e in code do
    e.forEach fun x => do
      let some (m, d, _) := visitedKey? x | return
      if !m.hasLooseBVars && !d.hasLooseBVars && !(← found.get).any (·.1 == m) then found.modify (·.push (m, d))
  found.get

/-- For every key that the rule looks up in a map that a loop goes through, prove
the case without it and the case in which the loop gets to it separately. -/
partial def splitKeys (seen : Array Expr := #[]) : TacticM Unit := do
  let (``Exists, #[_, .lam _ _ goal _]) := (← instantiateMVars (← getMainTarget)).getAppFnArgs | return
  let code ← withMainContext do allCode (goal.instantiate1 (mkConst ``Nat.zero))
  let maps ← withMainContext <| visitedMaps code
  if seen.isEmpty then
    for (m, _) in maps do learn (mkAppM ``keys_short #[m])
  let terms := code.flatMap (argsFirst · #[])
  let some (look, m, k, d) := terms.findSome? fun e => do
      let (``List.lookup, #[_, _, _, k, m]) := e.getAppFnArgs | none
      if seen.contains e || (visitedKey? k).isSome then none
      let (_, d) ← maps.find? (·.1 == m)
      return (e, m, k, d)
    | return
  let uses := terms.filter fun e =>
    (e.isAppOfArity ``Option.getD 3 || e.isAppOfArity ``Option.isSome 2) && e.getArg! 1 == look
  let c ← withMainContext do Term.exprToSyntax (← mkAppM ``key_cases #[m, k, d])
  evalTactic (← `(tactic| rcases $c:term with h | ⟨i, _, _, h⟩))
  let [gone, there] ← getGoals | throwError "no cases"
  let last : TacticM Expr := withMainContext do return (← getLCtx).lastDecl.get!.toExpr
  setGoals [gone]
  let h ← last
  for x in uses do
    learn (if x.isAppOf ``Option.getD then mkAppM ``absent_value #[x.getArg! 2, h] else mkAppM ``absent #[h])
  splitKeys (seen.push look)
  let done ← getGoals
  setGoals [there]
  if k.isFVar then evalTactic (← `(tactic| subst h))
  else
    let h ← last
    for x in uses do
      learn do
        let f ← withLocalDeclD `x (← inferType look) fun v => mkLambdaFVars #[v] (put x look v)
        let proof ← mkAppOptM ``present_value #[none, none, none, none, m, none, none, f, h]
        mkExpectedTypeHint proof (← Core.betaReduce (← inferType proof))
  splitKeys (seen.push look)
  setGoals (done ++ (← getGoals))

/-- Prepare for the loops over maps in a rule. -/
elab "split_keys" : tactic => splitKeys

/-- Prove that a rule returns true for some amount of fuel. -/
elab "one_rule" : tactic => do
  let g ← popMainGoal
  g.withContext do
    let T ← instantiateMVars (← g.getType)
    let (``Exists, #[nat, .lam _ _ eq _]) := T.getAppFnArgs | throwError "no loop"
    g.assign <| ← withLocalDeclD `vergo_fuel nat fun f => do
      let some (α, run, goal) := (eq.instantiate1 f).eq? | throwError "no loop"
      evaluate f T run #[] fun v p runs => do
        unless isOutcome v "done" do return ← mkFalseElim T (← conclude runs (mkConst ``False))
        let h ← mkCongrArg v.appFn! (← conclude runs (← openAll (← mkEq v.appArg! goal.appArg!)))
        return mkAppN (mkConst ``Ends.exists) #[α, ← mkLambdaFVars #[f] run, v, goal, p, h]

/-- Prove that a call ends, as `anyResult` says it. -/
elab "ends_rule" : tactic => do
  let g ← popMainGoal
  g.withContext do
    let T ← instantiateMVars (← g.getType)
    let (``Exists, #[R, relation]) := T.getAppFnArgs | throwError "no call"
    let .lam _ _ (.app (.app _ (.lam _ nat call _)) _) _ := relation | throwError "no call"
    let proof ← withLocalDeclD `vergo_fuel nat fun f => do
      -- The call itself stays closed otherwise.
      let some e ← delta? (call.instantiate1 f) | throwError "no call"
      evaluate f T e.headBeta #[] fun v p runs => do
        unless isOutcome v "done" do return ← mkFalseElim T (← conclude runs (mkConst ``False) 100000)
        return mkAppN (mkConst ``Exists.intro [1]) #[R, relation, ← tuple v.getAppArgs, p]
    g.assign proof

/-- `T`, which says that a call ends, for any lists in place of those that the
call gets, such as a part of a text. Whether a call ends hardly ever depends on
which part it is. Also returns what gives `T` from that. -/
def forAnyLists (T : Expr) : TacticM (Expr × Array Expr) := do
  let (``Exists, #[_, .lam _ _ (.app (.app _ (.lam _ _ call _)) _) _]) := T.getAppFnArgs | throwError "no call"
  let some most ← lengthLimit? | throwError "no limit"
  let lists ← (dedupe call.getAppArgs).filterM fun x => do
    if x.hasLooseBVars || !x.hasFVar then return false
    return (← whnfR (← inferType x)).isAppOfArity ``List 1
  if lists.isEmpty then throwError "no lists"
  let short (x : Expr) : TacticM Expr := do mkAppM ``LE.le #[← lengthOf x, most]
  let proofs ← lists.mapM fun x => do
    proveBy (← short x) `(tactic| ((try simp only [List.length_drop, List.length_take, List.length_append, List.length_cons, List.length_nil]); omega))
  let any ← withLocalDeclsDND (← lists.mapIdxM fun i x => return (Name.mkSimple s!"part{i}", ← inferType x)) fun xs => do
    let sizes ← xs.mapM short
    let goal := (lists.zip xs).foldl (fun e (x, y) => put e x y) T
    mkForallFVars xs (← sizes.foldrM (mkArrow · ·) goal)
  if any.hasFVar || any.hasMVar then throwError "it depends on other inputs"
  return (any, lists ++ proofs)

/-- Prove a rule that is true for any results of the functions with loops, which
is much less work. Then it is left to show that these functions end. A call of
the same function with another list needs no new proof. -/
elab "any_rule" : tactic => do
  let any (t : TacticM Syntax) (results := `vergo.any_results) : TacticM Unit := do
    withTheReader Core.Context (fun c => { c with options := c.options.setBool results true }) (do evalTactic (← t))
  unless ← limited 100000 (do any `(tactic| one_rule); return true) false do
    let env ← getEnv
    unless (calleesIn env .anonymous).any (severalLoops env) do throwError "the results matter"
    any `(tactic| one_rule) `vergo.any_long_results
  let mut proved : Array (Expr × Expr) := #[]
  repeat
    let g :: rest ← getGoals | break
    let general? ← g.withContext do
      try some <$> forAnyLists (← instantiateMVars (← g.getType)) catch _ => pure none
    let some (general, args) := general? | any `(tactic| ends_rule)
    if let some (_, proof) := proved.find? (·.1 == general) then
      g.assign (mkAppN proof args)
      setGoals rest
      continue
    let done ← observing? do
      let proof ← withLCtx {} {} <| mkFreshExprSyntheticOpaqueMVar general
      setGoals [(← proof.mvarId!.intros).2]
      any `(tactic| ends_rule)
      g.assign (mkAppN proof args)
      setGoals ((← getGoals) ++ rest)
      return proof
    match done with
    | some proof => proved := proved.push (general, proof)
    | none => any `(tactic| ends_rule)

/-- Prove a rule, in cases if a loop goes through a map. -/
macro "loop_rule" : tactic => `(tactic| (split_keys <;> (learn_sets; first | within 1000000 => any_rule | one_rule)))

/-- Prove a rule that parses constants: calculate its result in the kernel, which
is quick with large numbers. The search for a proof knows nothing about constants. -/
elab "constant_rule" : tactic => do
  let g ← popMainGoal
  g.withContext do
    let T ← instantiateMVars (← g.getType)
    let (``Exists, #[_, .lam _ _ eq _]) := T.getAppFnArgs | throwError "no loop"
    let fuel := mkNatLit 1000
    let some (α, run, goal) := (eq.instantiate1 fuel).eq? | throwError "no loop"
    unless goal.isApp do throwError "no result"
    let calculate (e : Expr) : MetaM Expr := do ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)
    let last ← calculate run
    unless last.isApp && last.appFn! == goal.appFn! do throwError "the input matters"
    unless (← calculate last.appArg!) == goal.appArg! do throwError "the input matters"
    g.assign (← mkAppOptM ``Exists.intro #[none, T.appArg!, fuel, mkApp2 (mkConst ``Eq.refl [1]) α goal])

end RuleLoop
