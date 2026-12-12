import Model
import Trace

open Machine

def initial (cap : Word) : State := ⟨cap, cap, 0, 0⟩

def Valid (cap : Word) (s : State) : Prop :=
  s.f_Capacity = cap ∧
  s.f_Free.toNat + s.f_Held.toNat + s.f_Used.toNat = cap.toNat

-- Use natural numbers so a wrapped addition cannot satisfy the specification.
def buckets (s : State) : Nat × Nat × Nat :=
  (s.f_Free.toNat, s.f_Held.toNat, s.f_Used.toNat)

def Effect (s : State) (e : Event) : Prop :=
  let (t, flag) := dispatch s e
  let (f, h, u) := buckets s
  match e with
  | .on_Reserve n =>
    if n.toNat ≤ f then flag = some true ∧ buckets t = (f - n.toNat, h + n.toNat, u)
    else (t, flag) = (s, some false)
  | .on_Commit n =>
    if n.toNat ≤ h then flag = some true ∧ buckets t = (f, h - n.toNat, u + n.toNat)
    else (t, flag) = (s, some false)
  | .on_Release n =>
    if n.toNat ≤ u then flag = some true ∧ buckets t = (f + n.toNat, h, u - n.toNat)
    else (t, flag) = (s, some false)
  | .on_Cancel => flag = none ∧ buckets t = (f + h, 0, u)

def Contract : Prop :=
  (∀ cap s events, Valid cap s → Vergo.Trace.AllSteps step Effect s events) ∧
  (∀ cap s events, Valid cap s → Valid cap (Vergo.Trace.run step s events)) ∧
  (∀ cap events, Valid cap (Vergo.Trace.run step (initial cap) events))
