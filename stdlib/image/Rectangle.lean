import Model
import Trace

open GoRecords Machine

def WellFormed (r : Rectangle) : Prop :=
  r.f_Min.f_X ≤ r.f_Max.f_X ∧ r.f_Min.f_Y ≤ r.f_Max.f_Y

abbrev IsEmpty (r : Rectangle) : Prop :=
  r.f_Max.f_X ≤ r.f_Min.f_X ∨ r.f_Max.f_Y ≤ r.f_Min.f_Y

def Inside (r : Rectangle) (p : Point) : Prop :=
  r.f_Min.f_X ≤ p.f_X ∧ p.f_X < r.f_Max.f_X ∧
  r.f_Min.f_Y ≤ p.f_Y ∧ p.f_Y < r.f_Max.f_Y

def Covers (outer inner : Rectangle) : Prop :=
  ∀ p, Inside inner p → Inside outer p

def zeroRectangle : Rectangle :=
  ⟨⟨0, 0⟩, ⟨0, 0⟩⟩

def sortCorners (r : Rectangle) : Rectangle :=
  ⟨⟨min r.f_Min.f_X r.f_Max.f_X, min r.f_Min.f_Y r.f_Max.f_Y⟩,
   ⟨max r.f_Min.f_X r.f_Max.f_X, max r.f_Min.f_Y r.f_Max.f_Y⟩⟩

def CanonLaw (r out : Rectangle) : Prop :=
  out = sortCorners r ∧ WellFormed out ∧ step out .on_Canon = out

def IntersectLaw (r s out : Rectangle) : Prop :=
  WellFormed out ∧
  (∀ p, Inside out p ↔ Inside r p ∧ Inside s p) ∧
  (IsEmpty out → out = zeroRectangle)

def UnionLaw (r s out : Rectangle) : Prop :=
  Covers out r ∧ Covers out s ∧
  (∀ bound, Covers bound r → Covers bound s → Covers bound out) ∧
  (IsEmpty r → out = s) ∧
  (¬ IsEmpty r → IsEmpty s → out = r) ∧
  (WellFormed r → WellFormed s → WellFormed out)

def StepLaw (r : State) (e : Event) : Prop :=
  match e with
  | .on_Canon => CanonLaw r (step r e)
  | .on_Intersect s => IntersectLaw r s (step r e)
  | .on_Union s => UnionLaw r s (step r e)

def Contract : Prop :=
  ∀ start events, Vergo.Trace.AllSteps step StepLaw start events
