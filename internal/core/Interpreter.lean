import Std

/- A typed embedding of structured SSA. Inputs are Lean binders. Expressions
   and edges are specialized at those binders, with a single interpreter for
   every signature. A transition returns the whole new state at once. -/
namespace Vergo
inductive Expr : Type → Type 1 where
  | val {α : Type} (x : α) : Expr α
  | unary {α β : Type} (f : α → β) (x : Expr α) : Expr β
  | binary {α β γ : Type} (f : α → β → γ) (x : Expr α) (y : Expr β) : Expr γ

def value {α : Type} : Expr α → α
  | .val x => x
  | .unary f x => f (value x)
  | .binary f x y => f (value x) (value y)

inductive Code (α : Type) where
  | yield (value : α)
  | branch (test : Prop) [d : Decidable test] (yes no : Code α)
  | bindOption {β : Type} (result : Option β) (failure : Code α) (success : β → Code α)

def eval {α : Type} : Code α → α
  | .yield a => a
  | @Code.branch _ p d t f => @ite α p d (eval t) (eval f)
  | .bindOption result failure success =>
    match result with
    | none => eval failure
    | some value => eval (success value)

theorem eval_bindOption {α β : Type} (result : Option β) (failure : Code α)
    (success : β → Code α) : eval (.bindOption result failure success) =
      result.elim (eval failure) (fun value => eval (success value)) := by
  cases result <;> rfl

-- Depth is consumed only by the recursive continuation, not by the loop driver.
def driveRec {ρ : Type} (exhausted : ρ) (invoke : ρ → ρ) : Nat → ρ
  | 0 => exhausted
  | d+1 => invoke (driveRec exhausted invoke d)

def drive {σ ρ α : Type} (step : σ → Code α) (edge : α → Sum σ ρ) (timeout : ρ) :
    Nat → σ → ρ
  | 0, _ => timeout
  | n+1, state =>
    match edge (eval (step state)) with
    | .inl next => drive step edge timeout n next
    | .inr done => done

/-- Reinterpret the low machine bits as a signed two's-complement integer. -/
def signedWord (x modulus sign : Nat) : Int :=
  let n := x % modulus
  if n < sign then Int.ofNat n else Int.ofNat n - Int.ofNat modulus

-- Arithmetic and memory primitives of the quoted program.
def read (xs : List Nat) (n : Nat) := xs[n]?.getD 0
def wrap (n modulus : Nat) := n % modulus
def sub (x y m : Nat) := if y ≤ x then x-y else x+m-y
def shr (x n : Nat) := x / 2^n
def bitclear (x y : BitVec 64) := x &&& (~~~y)
end Vergo
