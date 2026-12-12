
namespace SearchIR

inductive Relation where
  | lt | le | gt | ge | eq | ne

structure Program where
  width : Nat
  shift : Nat
  advance : Nat
  reverse : Bool
  loopTest : Relation
  exitTest : Relation
  equality : Relation
  nanTest : Relation

def code : Program := ⟨%d, %d, %d, %t, .%s, .%s, .%s, .%s⟩

def test (x y : Nat) : Relation → Bool
  | .lt => decide (x < y)
  | .le => decide (x ≤ y)
  | .gt => decide (x > y)
  | .ge => decide (x ≥ y)
  | .eq => decide (x = y)
  | .ne => decide (x ≠ y)

def pivot (p : Program) (l h : Nat) : Nat :=
  ((l + h) %% 2^p.width) / 2^p.shift

def exec (p : Program) (xs : List Nat) (k l h : Nat) : Step :=
  if test l h p.loopTest then
    let m := pivot p l h
    if m < xs.length then
      let x := xs[m]?.getD 0
      if (if p.reverse then Cmp.implementation k x else Cmp.implementation x k) then
        if m + p.advance < 2^(p.width-1) then .next (m+p.advance) h else .invalid
      else .next l m
    else .invalid
  else if test l xs.length p.exitTest then
    if l < xs.length then
      let x := xs[l]?.getD 0
      .done l (test x k p.equality || (test x x p.nanTest && test k k p.nanTest))
    else .invalid
  else .done l false

def drive (p : Program) (xs : List Nat) (k : Nat) : Nat → Nat → Nat → Option (Nat × Bool)
  | 0, _, _ => none
  | f+1, l, h =>
    match exec p xs k l h with
    | .next a b => drive p xs k f a b
    | .invalid => none
    | .done i v => some (i, v)

def start (xs : List Nat) (k : Nat) := drive code xs k (xs.length+1) 0 xs.length

end SearchIR

open SearchIR in
theorem search_step (xs : List Nat) (k l h : Nat) :
    step xs k l h = exec code xs k l h := by
  by_cases inside : l < xs.length <;>
    simp [step, midpoint, indexLimit, isNaN, exec, code, test, pivot, inside]

theorem search_run (xs : List Nat) (k f l h : Nat) :
    run xs k f l h = SearchIR.drive SearchIR.code xs k f l h := by
  induction f generalizing l h with
  | zero => rfl
  | succ f ih =>
    rw [run, SearchIR.drive, search_step]
    cases SearchIR.exec SearchIR.code xs k l h <;> simp [ih]

def Agreement : Prop :=
  (∀ xs k l h, step xs k l h = SearchIR.exec SearchIR.code xs k l h) ∧
  (∀ xs k f l h, run xs k f l h = SearchIR.drive SearchIR.code xs k f l h) ∧
  (∀ xs k, implementation xs k = SearchIR.start xs k)

theorem validated : Agreement :=
  ⟨search_step, search_run, fun xs k => search_run xs k (xs.length+1) 0 xs.length⟩
