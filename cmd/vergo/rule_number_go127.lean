open RuleNumber in
private theorem FORMAT.small (i : Int) (h : 0 ≤ i ∧ i < 100) : FORMAT.Callee0.implementation i = .done (decimal i) := by
  have : ∀ k : Fin 100, FORMAT.Callee0.implementation (k.val : Int) = .done (decimal (k.val : Int)) := by decide +kernel
  have := this ⟨i.toNat, by omega⟩
  rwa [show ((i.toNat : Nat) : Int) = i by omega] at this
open RuleNumber in
private theorem FORMAT.count (u : BitVec 64) : FORMAT.Callee1.implementation u = goNumber bits .done .panic u := by
  rw [← (by decide +kernel : FORMAT.Callee1.Callee0.byteTable0 = bits)]; rfl
open RuleNumber in
private theorem FORMAT.pass (a : Text) (u n : BitVec 64) (i : Int) (xs : Text) : FORMAT.Callee2.step a u n i xs = goWrite pairs .next .done .panic n i xs := by
  rw [← (by decide +kernel : FORMAT.Callee2.byteTable0 = pairs)]; rfl
open RuleNumber in
private theorem FORMAT.digits (a : Text) (u : BitVec 64) (k f : Nat) (ha : a.length = k + 1) (hk : k < 20) (hu : u.toNat < 10 ^ (k + 1)) (hf : 4 ≤ f) :
    FORMAT.Callee2.implementation a u f = .done (pad (k + 1) u.toNat) := by
  show FORMAT.Callee2.run a u f u (a.length : Int) a = _
  rw [ha, RuleNumber.written _ _ _ (FORMAT.Callee2.run a u)
      (fun f n i xs m j ys h => by rw [FORMAT.Callee2.run, FORMAT.pass, h])
      (fun f n i xs ys h => by rw [FORMAT.Callee2.run, FORMAT.pass, h])
      f (k + 1) u a (by omega) (by omega) (by omega) hu, List.drop_of_length_le (by omega), List.append_nil]
open RuleNumber in
theorem FORMAT.written (i : Int) (h : -9223372036854775808 ≤ i ∧ i ≤ 9223372036854775807) (f : Nat) (hf : 4 ≤ f) :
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
  obtain ⟨k, hk, count, low, high⟩ := number_of Vergo.Outcome.done .panic u (by omega)
  rw [← FORMAT.count] at count
  have hw : (BitVec.ofInt 64 (1 + ((k + 1 : Nat) : Int))).toInt = ((k + 2 : Nat) : Int) := by rw [wrap64 _ (by omega)]; omega
  have ha : (((List.replicate 24 0 : List (BitVec 8)).take (k + 2)).drop 1).length = k + 1 := by simp; omega
  have run := FORMAT.digits _ u k f ha hk high hf
  have front : List.take 1 (List.replicate 24 (0 : BitVec 8)) = [0] := rfl
  have size := pad_length (k + 1) u.toNat
  rw [decimal_pad k i (by rw [← hu]; exact low) (by rw [← hu]; exact high), ← hu]
  by_cases neg : i < 0
  · rw [if_neg (by omega)]
    simp only [neg, if_true] at e ⊢
    rw [← e]
    simp only [count, Vergo.Outcome.bindOr, hw, Int.toNat_natCast, Int.reduceToNat, List.length_replicate, run, FORMAT.ran2, Vergo.Run.bind, front, List.drop_zero, List.length_append, List.length_cons, List.length_nil, List.length_set, size,
      List.cons_append, List.nil_append, List.set_cons_zero, List.length_take, List.length_drop]
    (repeat rw [if_pos (by omega)])
    rw [List.take_succ_cons, List.take_left' size]
  · rw [if_pos (by omega), if_neg (by omega)]
    simp only [neg, if_false] at e ⊢
    rw [← e]
    simp only [count, Vergo.Outcome.bindOr, hw, Int.toNat_natCast, Int.reduceToNat, List.length_replicate, run, FORMAT.ran2, Vergo.Run.bind, front, List.drop_zero, List.length_append, List.length_cons, List.length_nil, List.length_set, size,
      List.cons_append, List.nil_append, List.set_cons_zero, List.length_take, List.length_drop]
    (repeat rw [if_pos (by omega)])
    rw [List.take_succ_cons, List.take_left' size]; rfl
