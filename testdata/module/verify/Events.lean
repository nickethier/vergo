import Model
open Machine

def Contract : Prop := ∀ (q : State) (e : Event),
  dispatch q e = match e with
    | .on_Reset => (⟨0⟩, none)
    | .on_Take n =>
      if n > q.f_Remaining then (q, some false)
      else (⟨q.f_Remaining - n⟩, some true)
