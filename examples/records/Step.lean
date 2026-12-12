import Model
import Trace

open GoRecords

def OneStep : Prop :=
  ∀ (s : State) (p : Policy) (cost : BitVec 64),
    let next := implementation s p cost
    if s.f_Frozen = false ∧ p.f_Enabled = true ∧ cost ≤ p.f_Limit ∧ cost ≤ s.f_Remaining then
      next.f_Remaining = s.f_Remaining - cost ∧
      next.f_Accepted = s.f_Accepted + 1 ∧ next.f_Frozen = s.f_Frozen
    else next = s

abbrev Request := Policy × BitVec 64

def step (s : State) (e : Request) : State :=
  implementation s e.1 e.2

-- The reference ledger never reads the implementation's intermediate states.
structure Ledger where
  spent : Nat
  accepted : Nat

def account (start : State) (l : Ledger) (e : Request) : Ledger :=
  if start.f_Frozen = false ∧ e.1.f_Enabled = true ∧
     e.2.toNat ≤ e.1.f_Limit.toNat ∧ l.spent + e.2.toNat ≤ start.f_Remaining.toNat then
    ⟨l.spent + e.2.toNat, l.accepted + 1⟩
  else l

def Balanced (start s : State) (l : Ledger) : Prop :=
  s.f_Remaining.toNat + l.spent = start.f_Remaining.toNat ∧
  s.f_Accepted = start.f_Accepted + BitVec.ofNat _ l.accepted ∧
  s.f_Frozen = start.f_Frozen

def Contract : Prop :=
  OneStep ∧ ∀ start events,
    Balanced start (Vergo.Trace.run step start events)
      (Vergo.Trace.run (account start) ⟨0, 0⟩ events)
