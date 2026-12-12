import Contract
namespace Vergo

-- A function input consists of three words. Quot uses the first two.
inductive Arg where
  | a | b | c

abbrev Env := Arg → Word

def args (x y z : Word) : Env
  | .a => x
  | .b => y
  | .c => z

inductive Expr where
  | arg (slot : Arg)
  | add (x y : Expr)
  | sub (x y : Expr)

def eval (ρ : Env) : Expr → Nat
  | .arg slot => (ρ slot).val
  | .add x y => (eval ρ x + eval ρ y) % 18446744073709551616
  | .sub x y =>
      if eval ρ y ≤ eval ρ x then eval ρ x - eval ρ y
      else 18446744073709551616 + eval ρ x - eval ρ y

inductive Code where
  | branchLE (x y : Expr) (yes no : Code)
  | retLE (x y : Expr)
  | retFalse
  | retQuot (x y : Expr)

def run (ρ : Env) : Code → Outcome
  | .branchLE x y yes no =>
      if eval ρ x ≤ eval ρ y then run ρ yes else run ρ no
  | .retLE x y => .flag (decide (eval ρ x ≤ eval ρ y))
  | .retFalse => .flag false
  | .retQuot x y =>
      if eval ρ y = 0 then .divideByZero else .number (eval ρ x / eval ρ y)

-- Hoist a block equation through a branch. Translation can use the same
-- rule on each edge with a proof local to that edge's guard.
theorem branchRule (ρ : Env) (x y : Expr) (yes no : Code)
    (f g : Outcome)
    (hy : eval ρ x ≤ eval ρ y → run ρ yes = f)
    (hn : ¬ eval ρ x ≤ eval ρ y → run ρ no = g) :
    run ρ (.branchLE x y yes no) =
      (if eval ρ x ≤ eval ρ y then f else g) := by
  unfold run
  split
  · exact hy (by assumption)
  · exact hn (by assumption)

def fitIR : Code := .branchLE (.arg .b) (.arg .a)
  (.retLE (.arg .c) (.sub (.arg .a) (.arg .b))) .retFalse

def wrapIR : Code := .retLE (.add (.arg .b) (.arg .c)) (.arg .a)
def quotIR : Code := .retQuot (.arg .a) (.arg .b)

def fits (c u r : Word) : Outcome :=
  if u.val ≤ c.val then .flag (decide (r.val ≤ c.val - u.val)) else .flag false

theorem fits_terminates (c u r : Word) :
    ∃ b, run (args c u r) fitIR = .flag b := by
  by_cases h : u.val ≤ c.val <;> simp [fitIR, run, eval, args, h]

theorem fits_direct (c u r : Word) :
    run (args c u r) fitIR = .flag true ↔ capacity c u r := by
  by_cases h : u.val ≤ c.val <;>
    simp [fitIR, run, eval, args, h, capacity] <;> omega

theorem fits_sim (c u r : Word) :
    run (args c u r) fitIR = fits c u r := by
  apply branchRule (args c u r) (.arg .b) (.arg .a)
    (.retLE (.arg .c) (.sub (.arg .a) (.arg .b))) .retFalse
    (.flag (decide (r.val ≤ c.val - u.val))) (.flag false)
  · intro h
    change u.val ≤ c.val at h
    simp [run, eval, args, h]
  · intro _
    rfl

theorem fits_math (c u r : Word) :
    fits c u r = .flag true ↔ capacity c u r := by
  by_cases h : u.val ≤ c.val <;> simp [fits, h, capacity] <;> omega

theorem fits_composed (c u r : Word) :
    run (args c u r) fitIR = .flag true ↔ capacity c u r := by
  rw [fits_sim, fits_math]

theorem quot_direct (n d spare : Word) :
    run (args n d spare) quotIR = quotient n d := by
  rfl

-- Negative controls. Each proof exhibits disagreement, independent of
-- whether an automatic tactic happens to succeed on a universal claim.
def reversed (c u r : Word) : Outcome :=
  if u.val ≤ c.val then .flag false else .flag (decide (r.val ≤ c.val - u.val))

def narrow (x : Word) : Word := ⟨x.val % 256, by omega⟩

def suppressed (n d : Word) : Outcome := .number (n.val / d.val)

theorem reverse_witness :
    run (args 1 1 0) fitIR ≠ reversed 1 1 0 := by decide

theorem width_witness :
    run (args 256 0 1) fitIR ≠ fits (narrow 256) (narrow 0) (narrow 1) := by decide

theorem panic_witness :
    run (args 1 0 0) quotIR ≠ suppressed 1 0 := by decide

theorem wrap_witness :
    run (args 100 90 18446744073709551615) wrapIR = .flag true ∧
    ¬ capacity 100 90 18446744073709551615 := by
  unfold capacity
  decide

-- A single wrong program-selection decision contaminates both layers.
def wrongEquation (c u r : Word) : Outcome :=
  .flag (decide ((u.val + r.val) % 18446744073709551616 ≤ c.val))

theorem shared_error_agrees (c u r : Word) :
    run (args c u r) wrapIR = wrongEquation c u r := by rfl

theorem shared_error_observed :
    wrongEquation 100 90 18446744073709551615 ≠ fits 100 90 18446744073709551615 := by
  decide

-- One K3 header transition with simultaneous edge arguments, no loop proof.
inductive Edge where
  | back (idx acc : UInt8)
  | done (result : UInt8)
  deriving DecidableEq

def header (n i s : UInt8) : Edge :=
  if i < n then .back (i + 1) (s + i) else .done s

theorem back_step (n i s : UInt8) (h : i < n) :
    header n i s = .back (i + 1) (s + i) := by simp [header, h]

theorem edge_witness : header 24 23 253 = .back 24 20 := by decide

#print axioms fits_terminates
#print axioms fits_direct
#print axioms fits_sim
#print axioms fits_math
#print axioms fits_composed
#print axioms quot_direct
#print axioms reverse_witness
#print axioms width_witness
#print axioms panic_witness
#print axioms wrap_witness
#print axioms shared_error_agrees
#print axioms shared_error_observed
#print axioms back_step
#print axioms edge_witness
end Vergo
