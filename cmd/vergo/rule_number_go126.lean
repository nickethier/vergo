open RuleNumber in
private theorem FORMAT.small (i : Int) (h : 0 ≤ i ∧ i < 100) : FORMAT.Callee0.implementation i = .done (decimal i) := by
  have : ∀ k : Fin 100, FORMAT.Callee0.implementation (k.val : Int) = .done (decimal (k.val : Int)) := by decide +kernel
  have := this ⟨i.toNat, by omega⟩
  rwa [show ((i.toNat : Nat) : Int) = i by omega] at this
open RuleNumber in
private theorem FORMAT.pass (a : Text) (u : BitVec 64) (b0 b1 : Bool) (n : BitVec 64) (i : Int) (m : BitVec 32) (t : Int) (xs : Text) :
    FORMAT.Callee1.step a u b0 b1 n i m t xs = goPairs pairs pairText .next .done .panic b0 b1 n i m t xs := by
  rw [← (by decide +kernel : FORMAT.Callee1.byteTable0 = pairs), ← (by decide +kernel : FORMAT.Callee1.text0 = pairText)]; rfl
open RuleNumber in
theorem FORMAT.written (i : Int) (h : -9223372036854775808 ≤ i ∧ i ≤ 9223372036854775807) (f : Nat) (hf : 21 ≤ f) :
    FORMAT.implementation i f = .done (decimal i) := by
  unfold FORMAT.implementation
  by_cases tiny : 0 ≤ i ∧ i < 100
  · rw [if_pos tiny.1, if_pos tiny.2, FORMAT.small i tiny]; rfl
  have nat : ∃ u : BitVec 64, u.toNat = i.natAbs ∧ u = if i < 0 then 0 - BitVec.ofInt 64 i else BitVec.ofInt 64 i := by
    refine ⟨_, ?_, rfl⟩
    split
    · rw [BitVec.toNat_sub, BitVec.toNat_ofInt]; simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat]; omega
    · rw [BitVec.toNat_ofInt]; omega
  obtain ⟨u, hu, e⟩ := nat
  have small : u.toNat < 9223372036854775809 := by omega
  obtain ⟨k, ys, hk, run, size, out, low, high⟩ := whole _ _ _ (FORMAT.Callee1.run (List.replicate 24 0) u)
    (fun f b0 b1 n i m t xs c0 c1 q j l r ys h => by rw [FORMAT.Callee1.run, FORMAT.pass, h])
    (fun f b0 b1 n i m t xs j ys h => by rw [FORMAT.Callee1.run, FORMAT.pass, h]) 3 f u 24 (List.replicate 24 0) (by omega) (by omega) (by omega) (by simp) (by omega) (by omega) 0 0
  have run : FORMAT.Callee1.implementation (List.replicate 24 0) u f = .done ((23 - k : Nat) : Int) ys := by
    rw [show 23 - k = 24 - (k + 1) by omega]; exact run
  have size : ys.length = 24 := by rw [size]; rfl
  rw [show List.drop 24 (List.replicate 24 (0 : BitVec 8)) = [] from rfl, List.append_nil, show 24 - (k + 1) = 23 - k by omega] at out
  have hw : (BitVec.ofInt 64 (((23 - k : Nat) : Int) - 1)).toInt = ((22 - k : Nat) : Int) ∨ k = 23 := by
    by_cases h : k = 23
    · exact .inr h
    · exact .inl (by rw [wrap64 _ (by omega)]; omega)
  have hw := hw.resolve_right (by
    intro h; subst h; have := low (by omega); omega)
  have hk : k ≤ 22 := by
    apply Classical.byContradiction; intro h
    have e : k = 23 := by omega
    subst e; have := low (by omega); omega
  have keep : List.take 24 (List.replicate 24 (0 : BitVec 8)) = List.replicate 24 0 := rfl
  have all := List.take_of_length_le (Nat.le_of_eq size)
  rw [decimal_pad k i (by rw [← hu]; exact low) (by rw [← hu]; exact high), ← hu]
  have some : 0 < 24 := by omega
  by_cases neg : i < 0
  · rw [if_neg (by omega)]
    simp only [neg, if_true] at e ⊢
    rw [← e]
    simp only [Int.toNat_natCast, Int.reduceToNat, List.length_replicate, keep, List.drop_zero, run, FORMAT.ran1, Vergo.Run.bind, hw, List.length_set, size]
    (repeat rw [if_pos (by omega)])
    rw [List.take_of_length_le (by rw [List.length_set]; omega), drop_set _ _ _ (by omega), show 22 - k + 1 = 23 - k by omega, out]
  · rw [if_pos (by omega), if_neg (by omega)]
    simp only [neg, if_false] at e ⊢
    rw [← e]
    simp only [Int.toNat_natCast, Int.reduceToNat, List.length_replicate, keep, List.drop_zero, run, FORMAT.ran1, Vergo.Run.bind, size, all, out]
    (repeat rw [if_pos (by omega)])
