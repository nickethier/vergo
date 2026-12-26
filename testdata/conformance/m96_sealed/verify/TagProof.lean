import Contract

theorem proved : Contract := by
  intro s known
  have : s.f_Kind.toNat ≤ 4 := known
  simp only [implementation]
  repeat' split
  all_goals simp_all
  have h : ∀ n, s.f_Kind.toNat = n → n < 256 → s.f_Kind = BitVec.ofNat 8 n := by
    intro n e _
    rw [← e, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h0 : s.f_Kind.toNat ≠ 0 := fun e => by have := h 0 e (by decide); simp_all
  have h1 : s.f_Kind.toNat ≠ 1 := fun e => by have := h 1 e (by decide); simp_all
  have h2 : s.f_Kind.toNat ≠ 2 := fun e => by have := h 2 e (by decide); simp_all
  have h3 : s.f_Kind.toNat ≠ 3 := fun e => by have := h 3 e (by decide); simp_all
  omega
