namespace Vergo

/-- What a function with a loop did within its fuel. Its caller has its own
    results, so it first converts them to this type. -/
inductive Run (α : Type) where
  | done (value : α)
  | panic
  | exhausted
  deriving DecidableEq, Repr

def Run.bind (result : Run α) (next : α → β) (panic exhausted : β) : β :=
  match result with
  | .done x => next x
  | .panic => panic
  | .exhausted => exhausted

def Run.check (result : Run α) (next : α → Code β) (panic exhausted : β) : Code β :=
  match result with
  | .done x => next x
  | .panic => .yield panic
  | .exhausted => .yield exhausted

theorem Run.eval_check (result : Run α) (next : α → Code β) (panic exhausted : β) :
    eval (check result next panic exhausted) = bind result (fun x => eval (next x)) panic exhausted := by
  cases result <;> rfl

end Vergo
