
namespace SliceIR

inductive E where
  | lo | hi | key | size | lit (n : Nat)
  | read (i : E)
  | add (x y : E) | sub (x y : E) | div (x y : E)

inductive Rel where
  | eq | ne | lt | le | gt | ge

inductive Node where
  | branch (op : Rel) (x y : E) (yes no : Node)
  | done (x : E)
  | next (x y : E)

def limit : Nat := %d

def val (xs : List Nat) (k l h : Nat) : E → Nat
  | .lo => l
  | .hi => h
  | .key => k
  | .size => xs.length
  | .lit n => n
  | .read i => xs[val xs k l h i]?.getD 0
  | .add x y => val xs k l h x + val xs k l h y
  | .sub x y => val xs k l h x - val xs k l h y
  | .div x y => val xs k l h x / val xs k l h y

def safe (xs : List Nat) (k l h : Nat) : E → Bool
  | .read i => safe xs k l h i && decide (val xs k l h i < xs.length)
  | .add x y => safe xs k l h x && safe xs k l h y &&
      decide (val xs k l h x + val xs k l h y < limit)
  | .sub x y => safe xs k l h x && safe xs k l h y &&
      decide (val xs k l h y ≤ val xs k l h x)
  | .div x y => safe xs k l h x && safe xs k l h y && decide (0 < val xs k l h y)
  | _ => true

def choose (x y : Nat) (yes no : Step) : Rel → Step
  | .eq => if x = y then yes else no
  | .ne => if x ≠ y then yes else no
  | .lt => if x < y then yes else no
  | .le => if x ≤ y then yes else no
  | .gt => if x > y then yes else no
  | .ge => if x ≥ y then yes else no

def exec (xs : List Nat) (k l h : Nat) : Node → Step
  | .branch op x y a b =>
    if safe xs k l h x && safe xs k l h y then
      choose (val xs k l h x) (val xs k l h y) (exec xs k l h a) (exec xs k l h b) op
    else .invalid
  | .done x => if safe xs k l h x then .done (val xs k l h x) else .invalid
  | .next x y => if safe xs k l h x && safe xs k l h y then
      .next (val xs k l h x) (val xs k l h y) else .invalid

def body : Node := %s

def drive (xs : List Nat) (k : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | f+1, l, h =>
    match exec xs k l h body with
    | .invalid => none
    | .done i => some i
    | .next a b => drive xs k f a b

def start (xs : List Nat) (k : Nat) := drive xs k (xs.length+1) %s xs.length
end SliceIR

set_option linter.unusedSimpArgs false in
open SliceIR in
theorem slice_step (xs : List Nat) (k l h : Nat) :
    step xs k l h = exec xs k l h body := by
  simp [step, body, exec, choose, safe, val, limit, indexLimit, and_assoc]

theorem slice_run (xs : List Nat) (k f l h : Nat) :
    run xs k f l h = SliceIR.drive xs k f l h := by
  induction f generalizing l h with
  | zero => rfl
  | succ f ih =>
    rw [run, SliceIR.drive, slice_step]
    cases SliceIR.exec xs k l h SliceIR.body <;> simp [ih]

def SliceAgreement : Prop :=
  (∀ xs k l h, step xs k l h = SliceIR.exec xs k l h SliceIR.body) ∧
  (∀ xs k, implementation xs k = SliceIR.start xs k)

theorem slice_validated : SliceAgreement :=
  ⟨slice_step, fun xs k => slice_run xs k (xs.length+1) _ _⟩
