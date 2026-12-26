import Model
import CIDR

open GoRecords

def length (p : Prefix) : Nat := p.f_bitsPlusOne.toNat - 1

def packed (a : Addr) : BitVec 128 := a.f_addr.f_hi ++ a.f_addr.f_lo

-- IPv4 values are stored under the mapped /96 prefix. An invalid Prefix
-- is recognized by the zero length tag, independently of its address.
def Valid (p : Prefix) : Prop :=
  p.f_bitsPlusOne = 0 ∨
  (p.f_ip.f_z = 1 ∧ length p ≤ 32 ∧
    packed p.f_ip &&& IPv6Mask.topMask 96 = BitVec.ofNat 128 (65535 * 2^32)) ∨
  (p.f_ip.f_z = 2 ∧ length p ≤ 128)

-- Use the same high-bit membership predicate as Contains. In IPv4 the
-- upper 96 bits of every witness are fixed to the mapped representation.
def Intersects (p q : Prefix) : Prop :=
  let extra := if p.f_ip.f_z = 1 then 96 else 0
  p.f_bitsPlusOne ≠ 0 ∧ q.f_bitsPlusOne ≠ 0 ∧ p.f_ip.f_z = q.f_ip.f_z ∧
    ∃ a, CIDR.SamePrefix (length p + extra) (packed p.f_ip) a ∧
         CIDR.SamePrefix (length q + extra) (packed q.f_ip) a

def Contract : Prop :=
  ∀ p q, Valid p → Valid q →
    ∃ b, implementation p q = .done b ∧ (b = true ↔ Intersects p q)
