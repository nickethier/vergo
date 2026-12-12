import Model
import CIDR

open GoRecords CIDR

def ipv4 (a : Addr) : BitVec 32 := a.f_addr.f_lo.setWidth 32

def ipv6 (a : Addr) : BitVec 128 := a.f_addr.f_hi ++ a.f_addr.f_lo

/-- The extractor represents `z0`, `z4` and `z6noz` by 0, 1 and 2.
    IPv4 addresses store their payload in the low 32 bits of `::ffff:0:0/96`. -/
def AddrWellFormed (a : Addr) : Prop :=
  a.f_z = 1 → a.f_addr.f_hi = 0 ∧ a.f_addr.f_lo >>> (32 : Nat) = 65535

/-- Non-invalid prefixes carry an unzoned address and a length in its family's range. -/
def PrefixWellFormed (p : Prefix) : Prop :=
  AddrWellFormed p.f_ip ∧
    (0 < p.f_bitsPlusOne.toNat →
      (p.f_ip.f_z = 1 ∧ p.f_bitsPlusOne.toNat ≤ 33) ∨
      (p.f_ip.f_z = 2 ∧ p.f_bitsPlusOne.toNat ≤ 129))

def InPrefix (p : Prefix) (a : Addr) : Prop :=
  let bits := p.f_bitsPlusOne.toNat - 1
  0 < p.f_bitsPlusOne.toNat ∧
    ((p.f_ip.f_z = 1 ∧ a.f_z = 1 ∧ SamePrefix bits (ipv4 p.f_ip) (ipv4 a)) ∨
      (p.f_ip.f_z = 2 ∧ a.f_z = 2 ∧ SamePrefix bits (ipv6 p.f_ip) (ipv6 a)))

def Contract : Prop :=
  ∀ (p : Prefix) (a : Addr), PrefixWellFormed p → AddrWellFormed a →
    ∃ b, implementation p a = .done b ∧ (b = true ↔ InPrefix p a)
