namespace Vergo

inductive Fault where
  | explicitPanic | nilPointer | bounds | divideByZero | negativeShift
  deriving DecidableEq, Repr

-- An absent observation says nothing about the store. In particular it
-- cannot be used to reconstruct a pre-call snapshot after a panic.
inductive Execution (α σ : Type) where
  | returned (value : α) (state : Option σ)
  | panicked (cause : Fault) (payload : Option Nat) (state : Option σ)
  | exhausted
  | rejected
  deriving DecidableEq, Repr

-- A writer known to fault cannot provide a value to a normal continuation.
structure Failure (σ : Type) where
  cause : Fault
  payload : Option Nat
  state : σ
  deriving DecidableEq, Repr

def Failure.toExecution (f : Failure σ) : Execution α σ :=
  .panicked f.cause f.payload (some f.state)

namespace Execution

def bind (r : Execution α σ) (next : α → Option σ → Execution β σ) : Execution β σ :=
  match r with
  | .returned x s => next x s
  | .panicked c p s => .panicked c p s
  | .exhausted => .exhausted
  | .rejected => .rejected

def failureState : Execution α σ → Option σ
  | .panicked _ _ s => s
  | _ => none

theorem bind_failure (f : Failure σ) (next : α → Option σ → Execution β σ) :
    bind f.toExecution next = f.toExecution := rfl

theorem failure_observed (f : Failure σ) :
    failureState (α := α) f.toExecution = some f.state := rfl

-- Legacy checked options forget the reason a value is unavailable.
def toOption : Execution α σ → Option α
  | .returned x _ => some x
  | _ => none

theorem option_success (r : Execution α σ) (x : α) :
    r.toOption = some x ↔ ∃ s, r = .returned x s := by
  cases r <;> simp [toOption]

-- The outer Option is absence of a representable tagged outcome.
-- Neither exhaustion nor a rejected guard is a Go panic.
def toTagged : Execution α σ → Option (Outcome α)
  | .returned x _ => some (.done x)
  | .panicked .. => some .panic
  | _ => none

theorem tagged_panic (r : Execution α σ) :
    r.toTagged = some .panic ↔ ∃ c p s, r = .panicked c p s := by
  cases r <;> simp [toTagged]

theorem tagged_success (r : Execution α σ) (x : α) :
    r.toTagged = some (.done x) ↔ r.toOption = some x := by
  cases r <;> simp [toOption, toTagged]

-- The unwind ABI carries one cell and a uint64 payload, including zero.
-- Project only exits with all required observations.
def toTuple : Execution Nat Nat → Option (Bool × Nat × Nat × Nat)
  | .returned x (some s) => some (false, 0, x, s)
  | .panicked .explicitPanic (some p) (some s) => some (true, p, 0, s)
  | _ => none

theorem tuple_success (r : Execution Nat Nat) (x s : Nat) :
    r.toTuple = some (false, 0, x, s) ↔ r = .returned x (some s) := by
  cases r with
  | returned _ state => cases state <;> simp [toTuple]
  | panicked c p state => cases c <;> cases p <;> cases state <;> simp [toTuple]
  | _ => simp [toTuple]

theorem tuple_panic (r : Execution Nat Nat) (p s : Nat) :
    r.toTuple = some (true, p, 0, s) ↔ r = .panicked .explicitPanic (some p) (some s) := by
  cases r with
  | returned _ state => cases state <;> simp [toTuple]
  | panicked c payload state => cases c <;> cases payload <;> cases state <;> simp [toTuple]
  | _ => simp [toTuple]

end Execution
end Vergo
