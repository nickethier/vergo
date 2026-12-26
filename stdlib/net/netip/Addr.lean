import Model
import Trace
import WordArithmetic

open Machine

def packBits (a : GoRecords.uint128) : BitVec 128 := a.f_hi ++ a.f_lo

def pack (s : State) : BitVec 128 × Nat := (packBits s.f_addr, s.f_z)

-- The zone token is 1 for IPv4, 0 for an invalid address, and at least 2 for IPv6.
-- IPv4 endpoints use the low 32 bits of the mapped address. IPv6 endpoints
-- use the full 128 bits. Crossing either endpoint produces the zero Addr.
def spec (s : BitVec 128 × Nat) : Event → BitVec 128 × Nat
  | .on_Next =>
    if (if s.2 = 1 then s.1.setWidth 32 = BitVec.allOnes 32 else s.1 = BitVec.allOnes 128)
    then (0, 0)
    else (s.1 + 1, s.2)
  | .on_Prev =>
    if (if s.2 = 1 then s.1.setWidth 32 = 0 else s.1 = 0)
    then (0, 0)
    else (s.1 - 1, s.2)

def Contract : Prop :=
  ∀ s es, pack (Vergo.Trace.run step s es) = Vergo.Trace.run spec (pack s) es
