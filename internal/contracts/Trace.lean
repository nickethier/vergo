namespace Vergo.Trace

variable {S E T : Type}

/-- Process events in order, starting with the supplied state. -/
def run (step : S → E → S) (s : S) (events : List E) : S :=
  events.foldl step s

theorem run_append (step : S → E → S) (s : S) (xs ys : List E) :
    run step s (xs ++ ys) = run step (run step s xs) ys :=
  List.foldl_append

/-- Every finite trace, including every prefix, preserves I. -/
theorem invariant {step : S → E → S} {I : S → Prop} {s : S}
    (initial : I s) (preserve : ∀ x e, I x → I (step x e)) (events : List E) :
    I (run step s events) := by
  induction events generalizing s with
  | nil => exact initial
  | cons e es ih => exact ih (preserve s e initial)

/-- A local property holds at each event, evaluated in the state reached
by the preceding events. P can inspect the return value of a dispatch. -/
def AllSteps (step : S → E → S) (P : S → E → Prop) : S → List E → Prop
  | _, [] => True
  | s, e :: es => P s e ∧ AllSteps step P (step s e) es

theorem allSteps {step : S → E → S} {I : S → Prop} {P : S → E → Prop} {s : S}
    (initial : I s) (preserve : ∀ x e, I x → I (step x e))
    (localCase : ∀ x e, I x → P x e) (events : List E) :
    AllSteps step P s events := by
  induction events generalizing s with
  | nil => exact True.intro
  | cons e es ih => exact ⟨localCase s e initial, ih (preserve s e initial)⟩

/-- Compare a transition with an independent specification on the same events. -/
theorem related {step : S → E → S} {spec : T → E → T} {R : S → T → Prop}
    {s : S} {t : T} (initial : R s t)
    (preserve : ∀ x y e, R x y → R (step x e) (spec y e)) (events : List E) :
    R (run step s events) (run spec t events) := by
  induction events generalizing s t with
  | nil => exact initial
  | cons e es ih => exact ih (preserve s t e initial)

end Vergo.Trace
