
namespace ScanIR

inductive E where
  | i | key | acc | lit (n : Nat)
  | size (arg : Nat)
  | read (arg : Nat) (index : E)
  | add (x y : E) | lower (x y : E) | upper (x y : E)

inductive Rel where
  | eq | ne | lt | le | gt | ge

inductive Node where
  | branch (op : Rel) (x y : E) (yes no : Node)
  | constant (n : Int)
  | done (x : E)
  | next (index value : E)
  | call (op : Rel) (rhs : Int)
  | panic | invalid

def limit : Nat := %d

def input (xs ys : List Nat) (arg : Nat) := if arg = 0 then xs else ys

def val (xs ys : List Nat) (k i a : Nat) : E → Nat
  | .i => i
  | .key => k
  | .acc => a
  | .lit n => n
  | .size arg => (input xs ys arg).length
  | .read arg e => (input xs ys arg)[val xs ys k i a e]?.getD 0
  | .add x y => val xs ys k i a x + val xs ys k i a y
  | .lower x y => min (val xs ys k i a x) (val xs ys k i a y)
  | .upper x y => max (val xs ys k i a x) (val xs ys k i a y)

def safe (xs ys : List Nat) (k i a : Nat) : E → Bool
  | .read arg e => safe xs ys k i a e &&
      decide (val xs ys k i a e < (input xs ys arg).length)
  | .add x y => safe xs ys k i a x && safe xs ys k i a y &&
      decide (val xs ys k i a x + val xs ys k i a y < limit)
  | .lower x y | .upper x y => safe xs ys k i a x && safe xs ys k i a y
  | _ => true

def choose (x y : Nat) (yes no : Step) : Rel → Step
  | .eq => if x = y then yes else no
  | .ne => if x ≠ y then yes else no
  | .lt => if x < y then yes else no
  | .le => if x ≤ y then yes else no
  | .gt => if x > y then yes else no
  | .ge => if x ≥ y then yes else no

def testCall (x y : Int) : Rel → Step
  | .eq => .done (if x = y then 1 else 0)
  | .ne => .done (if x ≠ y then 1 else 0)
  | .lt => .done (if x < y then 1 else 0)
  | .le => .done (if x ≤ y then 1 else 0)
  | .gt => .done (if x > y then 1 else 0)
  | .ge => .done (if x ≥ y then 1 else 0)

set_option linter.unusedVariables false in
def invoke (xs ys : List Nat) (key : Nat) : Step :=
  %s

def exec (xs ys : List Nat) (k i a : Nat) : Node → Step
  | .invalid => .invalid
  | .panic => .panic
  | .constant n => .done n
  | .branch op x y t f =>
    if safe xs ys k i a x && safe xs ys k i a y then
      choose (val xs ys k i a x) (val xs ys k i a y)
        (exec xs ys k i a t) (exec xs ys k i a f) op
    else .invalid
  | .next x y =>
    if safe xs ys k i a x && safe xs ys k i a y then
      .next (val xs ys k i a x) (val xs ys k i a y)
    else .invalid
  | .done e =>
    if safe xs ys k i a e then .done (Int.ofNat (val xs ys k i a e)) else .invalid
  | .call op rhs =>
    match invoke xs ys k with
    | .done v => testCall v rhs op
    | other => other

def pre : Node := %s
def body : Node := %s

def drive (xs ys : List Nat) (k : Nat) : Nat → Nat → Nat → Step
  | 0, _, _ => .exhausted
  | f+1, i, a =>
    match exec xs ys k i a body with
    | .next j b => drive xs ys k f j b
    | other => other

def start (xs ys : List Nat) (k : Nat) : Step :=
  match exec xs ys k 0 0 pre with
  | .next i a => drive xs ys k (xs.length+1) i a
  | other => other

end ScanIR

set_option linter.unusedSimpArgs false in
open ScanIR in
theorem scan_step (xs ys : List Nat) (k i a : Nat) :
    step xs ys k i a = exec xs ys k i a body := by
  simp [step, body, exec, choose, safe, val, input, limit, indexLimit, and_assoc, apply_ite Step.done]

set_option linter.unusedSimpArgs false in
open ScanIR in
theorem scan_entry (xs ys : List Nat) (k : Nat) :
    entry xs ys k = exec xs ys k 0 0 pre := by
%s
theorem scan_run (xs ys : List Nat) (k f i a : Nat) :
    run xs ys k f i a = ScanIR.drive xs ys k f i a := by
  induction f generalizing i a with
  | zero => rfl
  | succ f ih =>
    rw [run, ScanIR.drive, scan_step]
    cases ScanIR.exec xs ys k i a ScanIR.body <;> simp [ih]

def ScanAgreement : Prop :=
  (∀ xs ys k i a, step xs ys k i a = ScanIR.exec xs ys k i a ScanIR.body) ∧
  (∀ xs ys k, entry xs ys k = ScanIR.exec xs ys k 0 0 ScanIR.pre) ∧
  (∀ xs ys k f i a, run xs ys k f i a = ScanIR.drive xs ys k f i a) ∧
  (∀ xs ys k, implementation xs ys k = ScanIR.start xs ys k)

theorem scan_validated : ScanAgreement := by
  refine ⟨scan_step, scan_entry, scan_run, ?_⟩
  intro xs ys k
  rw [implementation, ScanIR.start, scan_entry]
  cases ScanIR.exec xs ys k 0 0 ScanIR.pre <;> simp [scan_run]
