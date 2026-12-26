import Contract

open GoRecords IPv6Mask

-- Equal addresses after retaining only the shorter network prefix.
-- A mapped IPv6 address and an IPv4 address belong to different families.
def overlap (p q : Prefix) : Bool :=
  let n := min (length p) (length q) + (if p.f_ip.f_z = 1 then 96 else 0)
  decide (p.f_bitsPlusOne ≠ 0 ∧ q.f_bitsPlusOne ≠ 0 ∧ p.f_ip.f_z = q.f_ip.f_z ∧
    (packed p.f_ip &&& IPv6Mask.topMask n) = (packed q.f_ip &&& IPv6Mask.topMask n))

private def mask (n : Nat) : uint128 :=
  ⟨~~~(BitVec.allOnes 64 >>> n), BitVec.allOnes 64 <<< (128 - n)⟩

private theorem makeMask (n : Nat) (hn : n ≤ 128) :
    Callee3.Callee0.implementation n = .done (mask n) := by
  unfold Callee3.Callee0.implementation
  rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  simp only [Int.natCast_nonneg, show 0 ≤ 128 - (n : Int) by omega, ↓reduceIte,
    Int.toNat_natCast, show (128 - (n : Int)).toNat = 128 - n by omega, shiftLeftOrZero]
  rfl

private theorem bits (p : Prefix) (h : p.f_bitsPlusOne ≠ 0) :
    Callee2.implementation p = (length p : Int) := by
  unfold Callee2.implementation length
  rw [uint8ToInt (by decide), BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  have hp : p.f_bitsPlusOne.toNat ≠ 0 := fun he => h (BitVec.eq_of_toNat_eq he)
  omega

private def offset (a : Addr) : Nat := if a.f_z = 1 then 96 else 0

private def network (a : Addr) (n : Nat) : Addr :=
  ⟨Callee3.Callee1.implementation a.f_addr (mask (n + offset a)), a.f_z⟩

private theorem networkPacked (a : Addr) (n : Nat) (h : n + offset a ≤ 128) :
    packed (network a n) = packed a &&& topMask (n + offset a) := by
  rw [← split_mask _ h]
  exact BitVec.and_append.symm

private theorem project (a : Addr) (n : Nat) (hz : a.f_z = 1 ∨ a.f_z = 2)
    (hn : n + offset a ≤ 128) :
    ∃ p, Callee3.implementation a n = .done (p, false) ∧ p.f_ip = network a n := by
  unfold Callee3.implementation
  have nonneg := Int.natCast_nonneg n
  have small : n ≤ 128 := by omega
  rcases hz with h | h
  · simp [offset, h] at hn
    rw [if_neg (by omega), if_neg (by omega), if_pos h, if_neg (by omega),
      BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega),
      show 96 + (n : Int) = ((n+96 : Nat) : Int) by omega, makeMask _ (by omega)]
    refine ⟨_, rfl, ?_⟩
    simp [Callee3.Callee2.implementation, Callee3.Callee2.Callee0.implementation,
      Callee3.Callee2.Callee1.implementation, Callee3.Callee2.Callee1.Callee0.implementation,
      Callee3.Callee2.Callee2.implementation, h, network, offset, show (n : Int) ≤ 32 by omega]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      makeMask n small]
    refine ⟨_, rfl, ?_⟩
    simp [Callee3.Callee2.implementation, Callee3.Callee2.Callee0.implementation,
      Callee3.Callee2.Callee1.implementation, Callee3.Callee2.Callee1.Callee0.implementation,
      Callee3.Callee2.Callee2.implementation, h, network, offset, show (n : Int) ≤ 128 by omega]

private theorem addrEq (a b : Addr) (hz : a.f_z = b.f_z) :
    a = b ↔ packed a = packed b := by
  constructor
  · intro h; rw [h]
  · intro h
    have join (x y : BitVec 64) :
        (x ++ y).toNat = x.toNat * 2^64 + y.toNat := by
      rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
    have val := congrArg BitVec.toNat h
    unfold packed at val
    rw [join, join] at val
    have hi : a.f_addr.f_hi = b.f_addr.f_hi := BitVec.eq_of_toNat_eq (by omega)
    have lo : a.f_addr.f_lo = b.f_addr.f_lo := BitVec.eq_of_toNat_eq (by omega)
    rcases a with ⟨⟨_,_⟩,_⟩
    rcases b with ⟨⟨_,_⟩,_⟩
    simp_all

private theorem bounds (p : Prefix) (hp : Valid p) (h : p.f_bitsPlusOne ≠ 0) :
    (p.f_ip.f_z = 1 ∨ p.f_ip.f_z = 2) ∧ length p + offset p.f_ip ≤ 128 := by
  rcases hp with bad | ⟨z,le,_⟩ | ⟨z,le⟩
  · contradiction
  · simp [offset, z]; omega
  · simp [offset, z, le]

private theorem same (p q : Prefix) (hp : Valid p) (hq : Valid q)
    (a : p.f_bitsPlusOne ≠ 0) (b : q.f_bitsPlusOne ≠ 0)
    (eq : p.f_ip.f_z = q.f_ip.f_z) :
    implementation p q = .done (overlap p q) := by
  have pos (x : BitVec 8) (h : x ≠ 0) : x > 0 := by
    have : x.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
    rw [gt_iff_lt, BitVec.lt_def]; change 0 < x.toNat; omega
  unfold implementation overlap
  simp only [Callee0.implementation, pos _ a, pos _ b, decide_true, ↓reduceIte,
    a, b, ne_eq, not_false_eq_true, eq, true_and, Callee1.implementation,
    not_true_eq_false, bits _ a, bits _ b]
  by_cases pq : p = q
  · subst q; simp
  rw [if_neg pq]
  obtain ⟨zp,bp⟩ := bounds p hp a
  obtain ⟨zq,bq⟩ := bounds q hq b
  have off : offset p.f_ip = offset q.f_ip := by simp [offset,eq]
  let n := min (length p) (length q)
  have np : n + offset p.f_ip ≤ 128 := by unfold n; omega
  have nq : n + offset q.f_ip ≤ 128 := by unfold n; omega
  obtain ⟨x, hx, ex⟩ := project p.f_ip n zp np
  obtain ⟨y, hy, ey⟩ := project q.f_ip n zq nq
  have equal : x.f_ip = y.f_ip ↔ packed p.f_ip &&& topMask (n + offset q.f_ip) =
      packed q.f_ip &&& topMask (n + offset q.f_ip) := by
    rw [ex, ey, addrEq (network p.f_ip n) (network q.f_ip n) eq, networkPacked _ _ np, networkPacked _ _ nq, off]
  have zero (hn : n = 0) :
      packed p.f_ip &&& topMask (n + offset q.f_ip) =
      packed q.f_ip &&& topMask (n + offset q.f_ip) := by
    rw [hn, Nat.zero_add]
    by_cases v4 : q.f_ip.f_z = 1
    · have v4p := eq.trans v4
      rcases hp.resolve_left a with ⟨_,_,hp⟩ | ⟨bad,_⟩ <;> try omega
      rcases hq.resolve_left b with ⟨_,_,hq⟩ | ⟨bad,_⟩ <;> try omega
      simp [offset, v4, hp, hq]
    · simp [offset, v4, show topMask 0 = 0 by decide]
  change _ = Vergo.Outcome.done (decide (packed p.f_ip &&& topMask (n + offset q.f_ip) =
    packed q.f_ip &&& topMask (n + offset q.f_ip)))
  simp only [← equal]
  split <;> first
    | rw [show length p = n by unfold n; omega]
    | rw [show length q = n by unfold n; omega]
  all_goals
    by_cases hn : n = 0
    · have hxy := equal.mpr (zero hn)
      simp [hn,hxy]
    · simp [hn,hx,hy,Vergo.Outcome.bind]

private theorem result : ∀ p q, Valid p → Valid q → implementation p q = .done (overlap p q) := by
  intro p q hp hq
  by_cases a : p.f_bitsPlusOne = 0
  · simp [implementation, Callee0.implementation, a, overlap]
  by_cases b : q.f_bitsPlusOne = 0
  · simp [implementation, Callee0.implementation, b, overlap]
  by_cases eq : p.f_ip.f_z = q.f_ip.f_z
  · exact same p q hp hq a b eq
  have pq : p ≠ q := by intro h; subst q; contradiction
  have zp := (bounds p hp a).1
  have zq := (bounds q hq b).1
  rcases zp with zp|zp <;> rcases zq with zq|zq <;>
    simp_all [implementation, Callee0.implementation, Callee1.implementation, overlap]

theorem proved : Contract := by
  intro p q hp hq
  refine ⟨overlap p q, result p q hp hq, ?_⟩
  have addMin (x y z : Nat) : min (x + z) (y + z) = min x y + z := by omega
  simp only [overlap, Intersects, decide_eq_true_eq, CIDR.samePrefix_intersects,
    CIDR.masked_eq, addMin]
