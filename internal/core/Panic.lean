namespace Vergo
inductive Outcome (α : Type) where
  | done (value : α)
  | panic
  deriving DecidableEq, Repr

def Outcome.bind (result : Outcome α) (next : α → Outcome β) : Outcome β :=
  match result with
  | .done x => next x
  | .panic => .panic

def Outcome.check (result : Outcome β) (next : β → Code α) (failure : α) : Code α :=
  match result with
  | .done x => next x
  | .panic => .yield failure

theorem Outcome.eval_check (result : Outcome β) (next : β → Code α) (failure : α) :
    eval (check result next failure) =
      match result with
      | .done x => eval (next x)
      | .panic => failure := by cases result <;> rfl
end Vergo
