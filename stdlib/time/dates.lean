
/- The same for the functions that use the calendar. -/
namespace Source.Dates
open Source.Sub (join)

theorem or_three (x : Nat) : x ||| 3 = 4 * (x / 4) + 3 := by
  have a : 4 * (x / 4) ||| x % 4 = 4 * (x / 4) + x % 4 := join _ _ 2 (by omega) (by omega)
  have b : x % 4 ||| 3 = 3 := by
    have : x % 4 < 4 := by omega
    generalize x % 4 = r at this
    match r, this with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
  have c : 4 * (x / 4) ||| 3 = 4 * (x / 4) + 3 := join _ _ 2 (by omega) (by omega)
  rw [show 4 * (x / 4) + x % 4 = x by omega] at a
  calc x ||| 3 = (4 * (x / 4) ||| x % 4) ||| 3 := by rw [a]
    _ = 4 * (x / 4) ||| (x % 4 ||| 3) := Nat.or_assoc _ _ _
    _ = 4 * (x / 4) + 3 := by rw [b, c]

theorem small {x : Int} (h : -9223372036854775808 ≤ x) (k : x ≤ 9223372036854775807) : (BitVec.ofInt 64 x).toInt = x := wrap_id ⟨h, k⟩

theorem natInt {n : Nat} (h : n < 9223372036854775808) : (BitVec.ofNat 64 n).toInt = n := by
  rw [BitVec.toInt_ofNat', Int.bmod_def]; omega

theorem raw_abs (t : T) : Source.Hour.Callee0.implementation t = BitVec.ofNat 64 (seconds t (offset t)).toNat := by
  have s : Source.Hour.Callee0.Callee0.implementation t = (BitVec.ofInt 64 ((-62135596800 : Int) + second t)).toInt := by
    unfold Source.Hour.Callee0.Callee0.implementation; rw [show Source.Hour.Callee0.Callee0.Callee0.implementation t = second t from raw_sec t]
  have left : ∀ a b : Int, BitVec.ofInt 64 ((BitVec.ofInt 64 a).toInt + b) = BitVec.ofInt 64 (a + b) := by
    intro a b; rw [BitVec.ofInt_add, BitVec.ofInt_toInt, ← BitVec.ofInt_add]
  have e : ∀ o : Int, BitVec.ofInt 64 ((9223372028741760000 : Int) + (BitVec.ofInt 64 ((BitVec.ofInt 64 ((-62135596800 : Int) + second t)).toInt + o)).toInt)
      = BitVec.ofNat 64 (seconds t o).toNat := by
    intro o; unfold seconds; rw [hide_eq, left, Int.add_comm 9223372028741760000, left]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega
  have z := e 0
  rw [Int.add_zero, BitVec.ofInt_toInt] at z
  have m : moment t = (BitVec.ofInt 64 ((-62135596800 : Int) + second t)).toInt := by unfold moment wrap64; congr 2; omega
  unfold Source.Hour.Callee0.implementation offset offsetAt
  rw [s, m, BitVec.ofInt_toInt, BitVec.ofInt_toInt, z, e]
  by_cases a : t.«f_loc» = 0
  · simp only [a, ne_eq, not_true_eq_false, if_false, true_or, if_true]
  · by_cases b : t.«f_loc» = 1
    · simp only [b, ne_eq, not_true_eq_false, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true, if_false, or_true, if_true]
    · simp only [a, b, ne_eq, not_false_eq_true, if_false, or_false, if_true]

theorem seconds_nat (t : T) (o : Int) : ((seconds t o).toNat : Int) = seconds t o ∧ (seconds t o).toNat < 18446744073709551616 := by
  have := seconds_range t o; omega

theorem raw_days (t : T) (o : Int) : Source.Year.Callee1.implementation (BitVec.ofNat 64 (seconds t o).toNat) = BitVec.ofNat 64 (dayNumber t o).toNat := by
  have := seconds_nat t o
  unfold Source.Year.Callee1.implementation dayNumber
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (86400 : BitVec 64).toNat = 86400 from rfl]; omega

theorem days_range (t : T) (o : Int) : 0 ≤ dayNumber t o ∧ dayNumber t o < 213503982334602 := by
  have := seconds_range t o; unfold dayNumber; omega

theorem raw_mul (x : Nat) (h : x < 4294967296) : Source.Year.Callee2.Callee0.implementation 2939745 (BitVec.ofNat 32 x) =
    (BitVec.ofNat 32 (2939745 * x / 4294967296), BitVec.ofNat 32 (2939745 * x)) := by
  unfold Source.Year.Callee2.Callee0.implementation
  have e : ((BitVec.ofNat 64 (2939745 : BitVec 32).toNat) * (BitVec.ofNat 64 (BitVec.ofNat 32 x).toNat)).toNat = 2939745 * x := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (2939745 : BitVec 32).toNat = 2939745 from rfl,
      Nat.mod_eq_of_lt (show x < 2^32 by omega), Nat.mod_eq_of_lt (show x < 2^64 by omega), Nat.mod_eq_of_lt (show 2939745 < 2^64 by omega)]; omega
  rw [BitVec.toNat_ushiftRight, e, Nat.shiftRight_eq_div_pow]

theorem rest_nat (n : Nat) : (rest n).toNat = 4 * ((4 * n + 3) % 146097 / 4) + 3 := by
  have : (4 * (n : Int) + 3) % 146097 / 4 = (((4 * n + 3) % 146097 / 4 : Nat) : Int) := by
    rw [← show ((4 * n + 3 : Nat) : Int) = 4 * (n : Int) + 3 by omega, Int.natCast_ediv, Int.natCast_emod]; rfl
  unfold rest; rw [this]; omega

theorem cut {r : Nat} (h : r < 146100) : 2939745 * r / 4294967296 = r / 1461 ∧ 2939745 * r % 4294967296 / 2939745 = r % 1461 := by
  have e : 1461 * (r / 1461) + r % 1461 = r := Nat.div_add_mod _ _
  have l : r % 1461 < 1461 := Nat.mod_lt _ (by decide)
  have b : r / 1461 < 100 := by omega
  generalize r / 1461 = q at *
  generalize r % 1461 = s at *
  have w : 2939745 * r = 4294967296 * q + (149 * q + 2939745 * s) := by omega
  have x : 2939745 * r / 4294967296 = q ∧ 2939745 * r % 4294967296 = 149 * q + 2939745 * s := by omega
  rw [x.1, x.2]; omega

theorem toNat_div {x : Int} (h : 0 ≤ x) (k : Nat) : x.toNat / k = (x / (k : Int)).toNat := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  rw [← Int.natCast_ediv]; rfl

theorem toNat_mod {x : Int} (h : 0 ≤ x) (k : Nat) : x.toNat % k = (x % (k : Int)).toNat := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  rw [← Int.natCast_emod]; rfl

theorem raw_split (d : Int) (h : 0 ≤ d) (k : d < 213503982334602) :
    Source.Year.Callee2.implementation (BitVec.ofNat 64 d.toNat) = (BitVec.ofNat 64 (century d).toNat, rest d / 1461, marchDay d) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  have q : ((4 * BitVec.ofNat 64 n) + 3).toNat = 4 * n + 3 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, show (4 : BitVec 64).toNat = 4 from rfl, show (3 : BitVec 64).toNat = 3 from rfl]; omega
  have m : ((BitVec.ofNat 32 (((4 * BitVec.ofNat 64 n) + 3) % 146097).toNat) ||| 3) = BitVec.ofNat 32 (rest n).toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_umod, q, show (146097 : BitVec 64).toNat = 146097 from rfl, show (3 : BitVec 32).toNat = 3 from rfl,
      or_three, BitVec.toNat_ofNat]
    have : (4 * n + 3) % 146097 < 146097 := Nat.mod_lt _ (by decide)
    rw [Nat.mod_eq_of_lt (show (4 * n + 3) % 146097 < 2^32 by omega)]
    rw [rest_nat]; omega
  unfold Source.Year.Callee2.implementation
  have r : (rest n).toNat < 146100 ∧ ((rest n).toNat : Int) = rest n := by unfold rest; omega
  rw [show (n : Int).toNat = n from rfl, m, raw_mul _ (by omega)]
  simp only [Prod.mk.injEq]
  have cut := cut r.1
  have r2 : rest n / 1461 = (((rest n).toNat / 1461 : Nat) : Int) := by rw [Int.natCast_ediv, r.2]; rfl
  have r3 : rest n % 1461 / 4 = (((rest n).toNat % 1461 / 4 : Nat) : Int) := by rw [Int.natCast_ediv, Int.natCast_emod, r.2]; rfl
  have r4 : ((4 * n + 3) / 146097) = (century n).toNat := by
    have : (4 * (n : Int) + 3) / 146097 = (((4 * n + 3) / 146097 : Nat) : Int) := by
      rw [← show ((4 * n + 3 : Nat) : Int) = 4 * (n : Int) + 3 by omega, Int.natCast_ediv]; rfl
    unfold century; rw [this]; omega
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, q, show (146097 : BitVec 64).toNat = 146097 from rfl, BitVec.toNat_ofNat, r4]; omega
  · rw [cut.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), natInt (by omega), r2]
  · rw [BitVec.toNat_udiv, BitVec.toNat_udiv, BitVec.toNat_ofNat, show (2939745 : BitVec 32).toNat = 2939745 from rfl, show (4 : BitVec 32).toNat = 4 from rfl,
      show (2:Nat)^32 = 4294967296 from rfl, cut.2, natInt (by omega)]; unfold marchDay; rw [r3]

theorem raw_year (d : Int) (h : 0 ≤ d) (k : d < 213503982334602) :
    Source.Year.Callee4.implementation (BitVec.ofNat 64 (century d).toNat) (rest d / 1461) (Source.Year.Callee3.implementation (marchDay d)) = yearOf d := by
  have ⟨a1, a2, a3, a4, _⟩ := split d h k
  have e : (BitVec.ofNat 64 (((BitVec.ofNat 64 (century d).toNat) * 100) - 292277022400).toNat).toInt = century d * 100 - 292277022400 := by
    rw [BitVec.toInt_ofNat', BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, show (100 : BitVec 64).toNat = 100 from rfl,
      show (292277022400 : BitVec 64).toNat = 292277022400 from rfl, Int.bmod_def]; omega
  unfold Source.Year.Callee4.implementation Source.Year.Callee3.implementation yearOf
  rw [e, hide_eq, small (x := century d * 100 - 292277022400 + rest d / 1461) (by omega) (by omega)]
  simp only [ge_iff_le]
  by_cases j : 306 ≤ marchDay d
  · simp only [if_pos j]; exact small (by omega) (by omega)
  · simp only [if_neg j]; exact small (by omega) (by omega)

theorem raw_month (d : Int) (h : 0 ≤ d) (k : d < 213503982334602) :
    Source.ToDate.Callee2.Callee4.implementation (Source.ToDate.Callee2.Callee1.implementation (marchDay d)).1 (Source.ToDate.Callee2.Callee2.implementation (marchDay d)) = monthOf d ∧
    (Source.ToDate.Callee2.Callee1.implementation (marchDay d)).2 = dayOf d := by
  have ⟨_, _, _, _, a5, a6, _⟩ := split d h k
  have ⟨b1, b2, b0, b3, _⟩ := RuleCalendar.table' a5 a6
  unfold Source.ToDate.Callee2.Callee4.implementation Source.ToDate.Callee2.Callee1.implementation Source.ToDate.Callee2.Callee2.implementation monthOf dayOf
  simp only [hide_eq, ge_iff_le]
  have e : ((2141 * (BitVec.ofInt 32 (marchDay d))) + 197913 : BitVec 32).toNat = 2141 * (marchDay d).toNat + 197913 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofInt, show (2141 : BitVec 32).toNat = 2141 from rfl, show (197913 : BitVec 32).toNat = 197913 from rfl]; omega
  have f : ((2141 * (BitVec.ofInt 32 (marchDay d))) + 197913 &&& 65535 : BitVec 32).toNat = (2141 * (marchDay d).toNat + 197913) % 65536 := by
    rw [BitVec.toNat_and, e]; exact Nat.and_two_pow_sub_one_eq_mod _ 16
  rw [BitVec.toNat_ushiftRight, e, BitVec.toNat_udiv, f, Nat.shiftRight_eq_div_pow, show (2141 : BitVec 32).toNat = 2141 from rfl,
    natInt (by omega), natInt (by omega)]
  have g1 : (((2141 * (marchDay d).toNat + 197913) / 2 ^ 16 : Nat) : Int) = (2141 * marchDay d + 197913) / 65536 := by
    rw [← show ((2141 * (marchDay d).toNat + 197913 : Nat) : Int) = 2141 * marchDay d + 197913 by omega, Int.natCast_ediv]; rfl
  have g2 : (((2141 * (marchDay d).toNat + 197913) % 65536 / 2141 : Nat) : Int) = (2141 * marchDay d + 197913) % 65536 / 2141 := by
    rw [← show ((2141 * (marchDay d).toNat + 197913 : Nat) : Int) = 2141 * marchDay d + 197913 by omega, Int.natCast_ediv, Int.natCast_emod]; rfl
  rw [g1, g2]
  constructor
  · rw [small (x := (if 306 ≤ marchDay d then 1 else 0) * 12) (by split <;> omega) (by split <;> omega), small (by split <;> omega) (by split <;> omega)]
    split <;> omega
  · rw [small (by omega) (by omega)]; omega

theorem raw_clock (t : T) (o : Int) : Source.Clock.Callee1.implementation (BitVec.ofNat 64 (seconds t o).toNat) =
    (clockOf t o / 3600, clockOf t o % 3600 / 60, clockOf t o % 60) := by
  have := seconds_nat t o
  have c : (BitVec.ofNat 64 (BitVec.ofNat 64 (seconds t o).toNat % 86400 : BitVec 64).toNat).toInt = clockOf t o := by
    unfold clockOf
    rw [BitVec.toNat_umod, BitVec.toNat_ofNat, show (86400 : BitVec 64).toNat = 86400 from rfl, natInt (by omega)]; omega
  have r : 0 ≤ clockOf t o ∧ clockOf t o < 86400 := by unfold clockOf; omega
  unfold Source.Clock.Callee1.implementation
  rw [c]
  clear c
  generalize clockOf t o = c at *
  rw [Int.tdiv_eq_ediv_of_nonneg r.1]
  rw [small (x := c / 3600) (by omega) (by omega), small (x := c / 3600 * 3600) (by omega) (by omega),
    small (x := c - c / 3600 * 3600) (by omega) (by omega), Int.tdiv_eq_ediv_of_nonneg (a := c - c / 3600 * 3600) (by omega),
    small (x := (c - c / 3600 * 3600) / 60) (by omega) (by omega), small (x := (c - c / 3600 * 3600) / 60 * 60) (by omega) (by omega), small (by omega) (by omega)]
  rw [show c - c / 3600 * 3600 = c % 3600 by omega, show c % 60 = c % 3600 - c % 3600 / 60 * 60 by omega]

end Source.Dates
open Source.Dates

theorem Source.In.proved (t : T) (l : BitVec 64) (h : Valid t) : Source.In.implementation t l = inZone t l := by
  unfold Source.In.implementation inZone Callee0.implementation
  rw [moved_eq t _ h]; repeat' split
  all_goals first | rfl | (simp_all; done) | (simp_all; rfl)

theorem Source.Year.proved (t : T) (_ : Valid t) : Source.Year.implementation t = year t := by
  have ⟨a, b⟩ := days_range t (offset t)
  unfold Source.Year.implementation year
  rw [show Callee0.implementation t = _ from raw_abs t, raw_days, raw_split _ a b, raw_year _ a b]

theorem Source.ToDate.proved (t : T) (_ : Valid t) : Source.ToDate.implementation t = date t := by
  have ⟨a, b⟩ := days_range t (offset t)
  have ⟨m, d⟩ := raw_month _ a b
  unfold Source.ToDate.implementation date
  rw [show Callee0.implementation t = _ from raw_abs t, show Callee1.implementation _ = _ from raw_days t _]
  unfold Callee2.implementation
  rw [show Callee2.Callee0.implementation _ = _ from raw_split _ a b]
  dsimp only
  rw [show Callee2.Callee3.implementation _ _ (Callee2.Callee2.implementation _) = _ from raw_year _ a b, m, d]

theorem Source.Month.proved (t : T) (_ : Valid t) : Source.Month.implementation t = month t := by
  have ⟨a, b⟩ := days_range t (offset t)
  have ⟨m, _⟩ := raw_month _ a b
  unfold Source.Month.implementation month
  rw [show Callee0.implementation t = _ from raw_abs t, show Callee1.implementation _ = _ from raw_days t _, show Callee2.implementation _ = _ from raw_split _ a b]
  rw [← m]; rfl

theorem Source.Day.proved (t : T) (_ : Valid t) : Source.Day.implementation t = day t := by
  have ⟨a, b⟩ := days_range t (offset t)
  have ⟨_, d⟩ := raw_month _ a b
  unfold Source.Day.implementation day
  rw [show Callee0.implementation t = _ from raw_abs t, show Callee1.implementation _ = _ from raw_days t _, show Callee2.implementation _ = _ from raw_split _ a b]
  rw [← d]; rfl

theorem Source.Clock.proved (t : T) (_ : Valid t) : Source.Clock.implementation t = clock t := by
  unfold Source.Clock.implementation clock
  rw [show Callee0.implementation t = _ from raw_abs t, raw_clock]

theorem raw_mod (t : T) (o : Int) (n : Nat) (h : 0 < n) (k : n < 1000000) : (BitVec.ofNat 64 (BitVec.ofNat 64 (seconds t o).toNat % BitVec.ofNat 64 n : BitVec 64).toNat).toInt = seconds t o % n := by
  have := seconds_nat t o
  have m := Nat.mod_lt (seconds t o).toNat h
  rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this.2, Nat.mod_eq_of_lt (show n < 2^64 by omega), natInt (by omega),
    Int.natCast_emod, this.1]

theorem Source.Hour.proved (t : T) (_ : Valid t) : Source.Hour.implementation t = hour t := by
  unfold Source.Hour.implementation hour
  rw [raw_abs, show (86400 : BitVec 64) = BitVec.ofNat 64 86400 from rfl, raw_mod t _ _ (by decide) (by decide), show ((86400 : Nat) : Int) = 86400 from rfl]
  have r : 0 ≤ seconds t (offset t) % 86400 ∧ seconds t (offset t) % 86400 < 86400 := by omega
  rw [Int.tdiv_eq_ediv_of_nonneg r.1, small (by omega) (by omega)]; rfl

theorem Source.Minute.proved (t : T) (_ : Valid t) : Source.Minute.implementation t = minute t := by
  unfold Source.Minute.implementation minute
  rw [show Callee0.implementation t = _ from raw_abs t, show (3600 : BitVec 64) = BitVec.ofNat 64 3600 from rfl, raw_mod t _ _ (by decide) (by decide), show ((3600 : Nat) : Int) = 3600 from rfl]
  have r : 0 ≤ seconds t (offset t) % 3600 ∧ seconds t (offset t) % 3600 < 3600 := by omega
  rw [Int.tdiv_eq_ediv_of_nonneg r.1, small (by omega) (by omega),
    show seconds t (offset t) % 3600 / 60 = clockOf t (offset t) % 3600 / 60 by unfold clockOf; omega]

theorem Source.Second.proved (t : T) (_ : Valid t) : Source.Second.implementation t = secondOf t := by
  unfold Source.Second.implementation secondOf
  rw [show Callee0.implementation t = _ from raw_abs t, show (60 : BitVec 64) = BitVec.ofNat 64 60 from rfl, raw_mod t _ _ (by decide) (by decide),
    show ((60 : Nat) : Int) = 60 from rfl, show seconds t (offset t) % 60 = clockOf t (offset t) % 60 by unfold clockOf; omega]

theorem Source.Weekday.proved (t : T) (_ : Valid t) : Source.Weekday.implementation t = weekday t := by
  have ⟨a, b⟩ := days_range t (offset t)
  unfold Source.Weekday.implementation weekday
  rw [show Callee0.implementation t = _ from raw_abs t, show Callee1.implementation _ = _ from raw_days t _]
  have e : Callee2.implementation (BitVec.ofNat 64 (dayNumber t (offset t)).toNat) = (dayNumber t (offset t) + 3) % 7 := by
    unfold Callee2.implementation
    rw [BitVec.toNat_umod, BitVec.toNat_add, BitVec.toNat_ofNat, show (3 : BitVec 64).toNat = 3 from rfl, show (7 : BitVec 64).toNat = 7 from rfl, natInt (by omega)]; omega
  rw [e]

theorem raw_leap (c y : Int) (hc : 0 ≤ c ∧ c < 5845580000) (hy : 0 ≤ y ∧ y < 100) (j : Int) (hj : j = 0 ∨ j = 1) :
    ((BitVec.ofInt 64 (Source.YearDay.Callee2.Callee3.implementation (BitVec.ofNat 64 c.toNat) y)) &&& (~~~(BitVec.ofInt 64 j))).toInt =
      if j = 0 ∧ y % 4 = 0 ∧ (y ≠ 0 ∨ c % 4 = 0) then 1 else 0 := by
  have q : BitVec.ofNat 64 c.toNat % 4 = 0 ↔ c % 4 = 0 := by
    rw [BitVec.toNat_eq, BitVec.toNat_umod, BitVec.toNat_ofNat, show (4 : BitVec 64).toNat = 4 from rfl, show (0 : BitVec 64).toNat = 0 from rfl]; omega
  have p : (BitVec.ofInt 64 (Int.tmod y 4)).toInt = y % 4 := by rw [Int.tmod_eq_emod_of_nonneg hy.1, small (by omega) (by omega)]
  unfold Source.YearDay.Callee2.Callee3.implementation
  simp only [q, p]
  rcases hj with rfl | rfl <;> by_cases h1 : y % 4 = 0 <;> by_cases h2 : y = 0 <;> by_cases h3 : c % 4 = 0 <;>
    first | (simp [h1, h2, h3]; done) | (simp [h1, h2, h3]; decide)

theorem Source.YearDay.proved (t : T) (_ : Valid t) : Source.YearDay.implementation t = yearDay t := by
  have ⟨a, b⟩ := days_range t (offset t)
  have ⟨a1, a2, a3, a4, a5, a6, _⟩ := split _ a b
  unfold Source.YearDay.implementation yearDay
  rw [show Callee0.implementation t = _ from raw_abs t, show Callee1.implementation _ = _ from raw_days t _]
  unfold Callee2.implementation
  rw [show Callee2.Callee0.implementation _ = _ from raw_split _ a b, year_day _ a b]
  have l := raw_leap _ _ ⟨a1, a2⟩ ⟨a3, a4⟩ (Callee2.Callee1.implementation (marchDay (dayNumber t (offset t)))) (by unfold Callee2.Callee1.implementation; split <;> simp)
  unfold Callee2.Callee4.implementation
  dsimp only
  rw [l]
  unfold Callee2.Callee1.implementation
  simp only [ge_iff_le]
  by_cases j : 306 ≤ marchDay (dayNumber t (offset t))
  · simp only [if_pos j, show ¬ ¬ 306 ≤ marchDay (dayNumber t (offset t)) from fun x => x j, false_and, if_false, show ¬ (1:Int) = 0 by decide]
    rw [small (x := 60 + _) (by omega) (by omega), small (x := 365 * 1) (by omega) (by omega), small (x := _ + 0) (by omega) (by omega), small (by omega) (by omega)]; omega
  · simp only [if_neg j, show (¬ 306 ≤ marchDay (dayNumber t (offset t))) = True from eq_true j, true_and]
    rw [small (x := 60 + _) (by omega) (by omega), small (x := 365 * 0) (by omega) (by omega), small (x := _ + _) (by split <;> omega) (by split <;> omega), small (by split <;> omega) (by split <;> omega)]
    split <;> omega

theorem wrap_small {x : Int} (h : -9223372036854775808 ≤ x) (k : x ≤ 9223372036854775807) : wrap64 x = x := small h k

theorem raw_norm (hi lo b : Int) (l : InRange lo) (p : 1 < b) (q : b ≤ 1000000000) :
    Source.Date.Callee0.implementation hi lo b = .done (if lo / b = 0 then hi else wrap64 (hi + lo / b), lo % b) := by
  have l' := l; unfold InRange at l'
  have z : b ≠ 0 := by omega
  have m0 := Int.emod_nonneg lo z
  have m1 := Int.emod_lt_of_pos lo (show 0 < b by omega)
  have e := Int.ediv_add_emod lo b
  unfold Source.Date.Callee0.implementation
  by_cases n : lo < 0
  · have a : (BitVec.ofInt 64 ((BitVec.ofInt 64 (0 - lo)).toInt - 1)).toInt = -lo - 1 := by
      simp only [BitVec.toInt_ofInt, Int.bmod_def]; omega
    have c1 := Int.ediv_nonneg (show 0 ≤ -lo - 1 by omega) (show 0 ≤ b by omega)
    have c2 := Int.ediv_le_self b (show 0 ≤ -lo - 1 by omega)
    have c3 : (-lo - 1) / b + 1 = -(lo / b) := by
      have := Int.negSucc_ediv
      have x0 := Int.ediv_add_emod (-lo - 1) b
      have x1 := Int.emod_nonneg (-lo - 1) z
      have x2 := Int.emod_lt_of_pos (-lo - 1) (show 0 < b by omega)
      have k : b * ((-lo - 1) / b + 1 + lo / b) = (b - 1 - (-lo - 1) % b) - lo % b := by rw [Int.mul_add, Int.mul_add]; omega
      generalize hu : (-lo - 1) / b + 1 + lo / b = u at *
      have : u = 0 := by
        rcases Int.lt_trichotomy u 0 with h | h | h
        · have := Int.mul_le_mul_of_nonneg_left (show u ≤ -1 by omega) (show 0 ≤ b by omega); omega
        · exact h
        · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ u by omega) (show 0 ≤ b by omega); omega
      omega
    have half : (-lo - 1) / b ≤ 4611686018427387904 := by
      have := Int.ediv_le_ediv (show 0 < b by omega) (show -lo - 1 ≤ 9223372036854775807 by omega)
      refine Int.le_trans this (Int.ediv_le_of_le_mul (show 0 < b by omega) ?_)
      have := Int.mul_le_mul_of_nonneg_left (show 2 ≤ b by omega) (show (0:Int) ≤ 4611686018427387904 by decide); omega
    rw [Int.tdiv_eq_ediv_of_nonneg (by rw [a]; omega), a, small (x := (-lo - 1) / b) (by omega) (by omega), small (x := 1 + (-lo - 1) / b) (by omega) (by omega),
      show 1 + (-lo - 1) / b = -(lo / b) by omega]
    have f : (BitVec.ofInt 64 (lo + (BitVec.ofInt 64 (-(lo / b) * b)).toInt)).toInt = lo % b := by
      have : -(lo / b) * b = lo % b - lo := by rw [Int.neg_mul, Int.mul_comm]; omega
      rw [this]; simp only [BitVec.toInt_ofInt, Int.bmod_def]; omega
    rw [f, if_pos n, if_pos z, if_neg (by omega), if_neg (by omega)]
    congr 2; unfold wrap64; congr 2; omega
  · have c1 := Int.ediv_nonneg (show 0 ≤ lo by omega) (show 0 ≤ b by omega)
    have c2 := Int.ediv_le_self b (show 0 ≤ lo by omega)
    rw [if_neg n]
    by_cases g : b ≤ lo
    · have c3 := Int.ediv_le_ediv (show 0 < b by omega) g
      rw [Int.ediv_self z] at c3
      have y := Int.mul_nonneg (show 0 ≤ b by omega) c1
      rw [if_pos g, if_pos z, Int.tdiv_eq_ediv_of_nonneg (by omega), small (x := lo / b) (by omega) (by omega), Int.mul_comm,
        small (x := b * (lo / b)) (by omega) (by omega), small (x := lo - b * (lo / b)) (by omega) (by omega), if_neg (by omega)]
      congr 2; omega
    · rw [if_neg g, Int.ediv_eq_zero_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]; rfl

/-- The same if the high part is an int. -/
theorem raw_norm' (hi lo b : Int) (h : InRange hi) (l : InRange lo) (p : 1 < b) (q : b ≤ 1000000000) :
    Source.Date.Callee0.implementation hi lo b = .done (wrap64 (hi + lo / b), lo % b) := by
  rw [raw_norm hi lo b l p q]
  by_cases z : lo / b = 0
  · rw [if_pos z, z, Int.add_zero, show wrap64 hi = hi from wrap_id h]
  · rw [if_neg z]

theorem raw_first (y m d : Int) (hm : 1 ≤ m) (km : m ≤ 12) :
    (Source.Date.Callee1.implementation y m d).toNat = ((first y m + d) % 18446744073709551616).toNat := by
  have u : (BitVec.ofInt 32 m).toNat = m.toNat := by rw [BitVec.toNat_ofInt]; omega
  have key : ∀ (j : BitVec 32) (i : Int), j.toNat = i.toNat → 0 ≤ i → i ≤ 1 → (m < 3 ↔ i = 1) →
      ((((146097 * ((((BitVec.ofInt 64 y) - (BitVec.ofNat 64 j.toNat)) + 292277022400) / 100)) / 4) + (BitVec.ofInt 64 (BitVec.ofInt 64 ((BitVec.ofInt 64 ((BitVec.ofNat 64 (((1461 * (BitVec.ofNat 32 ((((BitVec.ofInt 64 y) - (BitVec.ofNat 64 j.toNat)) + 292277022400) % 100).toNat)) / 4) + ((((979 * ((BitVec.ofInt 32 m) + (12 * j))) - 2919) : BitVec 32) >>> (5 : Nat))).toNat).toInt + (d : Int))).toInt - (1 : Int))).toInt)) : BitVec 64).toNat
        = ((first y m + d) % 18446744073709551616).toNat := by
    intro j i h0 h1 h2 h3
    have z : (((BitVec.ofInt 64 y) - (BitVec.ofNat 64 j.toNat)) + 292277022400).toNat = ((y - i + 292277022400) % 18446744073709551616).toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofInt, BitVec.toNat_ofNat, h0, show (292277022400 : BitVec 64).toNat = 292277022400 from rfl]; omega
    have w : ((979 * ((BitVec.ofInt 32 m) + (12 * j))) - 2919 : BitVec 32).toNat = (979 * (m + 12 * i) - 2919).toNat := by
      rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_mul, u, h0, show (979 : BitVec 32).toNat = 979 from rfl,
        show (12 : BitVec 32).toNat = 12 from rfl, show (2919 : BitVec 32).toNat = 2919 from rfl]; omega
    unfold first; rw [hide_eq]
    have i1 : (if m < 3 then (1:Int) else 0) = i := by split <;> omega
    have i2 : (if m < 3 then m + 12 else m) = m + 12 * i := by split <;> omega
    rw [i1, i2]
    have zr : 0 ≤ (y - i + 292277022400) % 18446744073709551616 ∧ (y - i + 292277022400) % 18446744073709551616 < 18446744073709551616 := by omega
    generalize (y - i + 292277022400) % 18446744073709551616 = x at *
    have p1 : (((BitVec.ofInt 64 y) - (BitVec.ofNat 64 j.toNat)) + 292277022400) = BitVec.ofNat 64 x.toNat := by
      apply BitVec.eq_of_toNat_eq; rw [z, BitVec.toNat_ofNat]; omega
    rw [p1]
    have mr : 0 ≤ m + 12 * i ∧ m + 12 * i ≤ 14 ∧ 3 ≤ m + 12 * i := by omega
    have p2 : ((1461 * (BitVec.ofNat 32 (BitVec.ofNat 64 x.toNat % 100 : BitVec 64).toNat)) / 4 + ((((979 * ((BitVec.ofInt 32 m) + (12 * j))) - 2919) : BitVec 32) >>> (5 : Nat)) : BitVec 32).toNat
        = (1461 * (x % 100) / 4 + (979 * (m + 12 * i) - 2919) / 32).toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_udiv, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, w, Nat.shiftRight_eq_div_pow,
        show (1461 : BitVec 32).toNat = 1461 from rfl, show (100 : BitVec 64).toNat = 100 from rfl, show (4 : BitVec 32).toNat = 4 from rfl]
      rw [Nat.mod_eq_of_lt (show x.toNat < 2^64 by omega), toNat_mod zr.1, show ((100 : Nat) : Int) = 100 from rfl]
      have : 0 ≤ x % 100 ∧ x % 100 < 100 := by omega
      have g0 : 0 ≤ 979 * (m + 12 * i) - 2919 ∧ 979 * (m + 12 * i) - 2919 < 20000 := by omega
      rw [toNat_div g0.1, show ((2 ^ 5 : Nat) : Int) = 32 from rfl]
      generalize (979 * (m + 12 * i) - 2919) = g at *
      generalize x % 100 = r at *
      rw [show 1461 * (r.toNat % 2 ^ 32) % 2 ^ 32 = (1461 * r).toNat by omega, toNat_div (by omega), show ((4 : Nat) : Int) = 4 from rfl]
      have : 0 ≤ 1461 * r / 4 ∧ 1461 * r / 4 < 40000 := by omega
      have : 0 ≤ g / 32 ∧ g / 32 < 700 := by omega
      omega
    have p3 : (146097 * (BitVec.ofNat 64 x.toNat / 100) / 4 : BitVec 64).toNat = (146097 * (x / 100) % 18446744073709551616 / 4).toNat := by
      rw [BitVec.toNat_udiv, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_ofNat, show (146097 : BitVec 64).toNat = 146097 from rfl,
        show (100 : BitVec 64).toNat = 100 from rfl, show (4 : BitVec 64).toNat = 4 from rfl]
      rw [Nat.mod_eq_of_lt (show x.toNat < 2^64 by omega), toNat_div zr.1, show ((100 : Nat) : Int) = 100 from rfl]
      have : 0 ≤ x / 100 := by omega
      generalize x / 100 = c at *
      rw [show 146097 * c.toNat = (146097 * c).toNat by omega, toNat_mod (by omega), show ((2 ^ 64 : Nat) : Int) = 18446744073709551616 from rfl,
        toNat_div (by omega)]; rfl
    have s1 : 0 ≤ 1461 * (x % 100) / 4 + (979 * (m + 12 * i) - 2919) / 32 ∧ 1461 * (x % 100) / 4 + (979 * (m + 12 * i) - 2919) / 32 < 100000 := by omega
    have s2 : 0 ≤ 146097 * (x / 100) % 18446744073709551616 / 4 ∧ 146097 * (x / 100) % 18446744073709551616 / 4 < 18446744073709551616 := by omega
    rw [BitVec.toNat_add, p3, p2, natInt (by omega)]
    generalize 1461 * (x % 100) / 4 = a1 at *
    generalize (979 * (m + 12 * i) - 2919) / 32 = a2 at *
    generalize 146097 * (x / 100) % 18446744073709551616 / 4 = a3 at *
    simp only [BitVec.toNat_ofInt, BitVec.toInt_ofInt, Int.bmod_def]
    omega
  unfold Source.Date.Callee1.implementation
  have t : (BitVec.ofInt 32 m) < 3 ↔ m < 3 := by rw [BitVec.lt_def, u, show (3 : BitVec 32).toNat = 3 from rfl]; omega
  by_cases c : m < 3
  · rw [if_pos (t.mpr c)]; exact key 1 1 rfl (by omega) (by omega) (by omega)
  · rw [if_neg (fun x => c (t.mp x))]; exact key 0 0 rfl (by omega) (by omega) (by omega)

/-- The seconds since 1970 of a date, before time.Date asks the time zone. -/
theorem raw_unix (D x : Int) (h : 0 ≤ D ∧ D < 18446744073709551616) :
    (BitVec.ofInt 64 ((-9223372028741760000 : Int) + (BitVec.ofInt 64 ((BitVec.ofInt 64 ((BitVec.ofNat 64 D.toNat).toInt * (86400 : Int))).toInt + x)).toInt)).toInt
      = wrap64 (D * 86400 + x - 9223372028741760000) := by
  have left : ∀ a b : Int, BitVec.ofInt 64 ((BitVec.ofInt 64 a).toInt + b) = BitVec.ofInt 64 (a + b) := by
    intro a b; rw [BitVec.ofInt_add, BitVec.ofInt_toInt, ← BitVec.ofInt_add]
  have right : ∀ a b : Int, BitVec.ofInt 64 (a + (BitVec.ofInt 64 b).toInt) = BitVec.ofInt 64 (a + b) := by
    intro a b; rw [BitVec.ofInt_add, BitVec.ofInt_toInt, ← BitVec.ofInt_add]
  have times : BitVec.ofInt 64 ((BitVec.ofNat 64 D.toNat).toInt * 86400) = BitVec.ofInt 64 (D * 86400) := by
    rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_mul, ← BitVec.ofInt_natCast, Int.toNat_of_nonneg h.1]
  unfold wrap64; rw [times, left, right]; congr 2; omega

theorem raw_second (a : Int) : (BitVec.ofInt 64 ((62135596800 : Int) + wrap64 a)).toInt = wrap64 (a + 62135596800) := by
  unfold wrap64; rw [BitVec.ofInt_add, BitVec.ofInt_toInt, ← BitVec.ofInt_add]; congr 2; omega

theorem raw_shift (a o : Int) : (BitVec.ofInt 64 (wrap64 a - o)).toInt = wrap64 (a - o) := by
  unfold wrap64; rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_toInt, ← BitVec.ofInt_add]; rfl

theorem raw_zone (e n : Int) (l : BitVec 64) (he : InRange e) (hn : 0 ≤ n ∧ n < 1000000000) :
    Source.Date.Callee3.implementation (zoned (wall (e * 1000000000 + n)) 2) l = zoned (wall (e * 1000000000 + n)) (if l = 1 then 0 else l) := by
  unfold InRange at he
  have V : Valid (zoned (wall (e * 1000000000 + n)) 2) := valid_wall (n := e * 1000000000 + n) (by omega)
  have q : total (zoned (wall (e * 1000000000 + n)) 2) = e * 1000000000 + n := total_wall _
  have := raw_strip _ V
  rw [q] at this
  unfold Source.Date.Callee3.implementation
  rw [show Source.Date.Callee3.Callee0.implementation _ = _ from this]
  unfold zoned; split <;> rfl

theorem Source.Date.proved (y m d h min s ns : Int) (l : BitVec 64) (hy : InRange y) (hm : InRange m) (hd : InRange d) (hh : InRange h)
    (hmin : InRange min) (hs : InRange s) (hns : InRange ns) : Source.Date.implementation y m d h min s ns l = makeDate y m d h min s ns l := by
  unfold Source.Date.implementation makeDate
  by_cases a : l = 0
  · rw [if_pos a, if_pos a]
  rw [if_neg a, if_neg a, raw_norm' _ _ _ hy (toInt_range _) (by decide) (by decide), raw_norm' _ _ _ hs hns (by decide) (by decide)]
  dsimp only [Vergo.Outcome.bind]
  rw [raw_norm' _ _ _ hmin (wrap64_range _) (by decide) (by decide)]
  dsimp only
  rw [raw_norm' _ _ _ hh (wrap64_range _) (by decide) (by decide)]
  dsimp only
  rw [raw_norm' _ _ _ hd (wrap64_range _) (by decide) (by decide)]
  dsimp only
  unfold utcDate zoneDate
  have all : InRange y ∧ InRange m ∧ InRange d ∧ InRange h ∧ InRange min ∧ InRange s ∧ InRange ns := ⟨hy, hm, hd, hh, hmin, hs, hns⟩
  rw [hide_eq, hide_eq, if_pos all, if_pos all]
  unfold dateSeconds
  dsimp only
  rw [show (BitVec.ofInt 64 (m - 1)).toInt = wrap64 (m - 1) from rfl]
  generalize wrap64 (h + wrap64 (min + wrap64 (s + ns / 1000000000) / 60) / 60) = h1
  generalize wrap64 (min + wrap64 (s + ns / 1000000000) / 60) = min1
  generalize wrap64 (s + ns / 1000000000) = s1
  generalize wrap64 (d + h1 / 24) = d1
  generalize wrap64 (m - 1) = m1
  generalize wrap64 (y + m1 / 12) = y1
  have r1 : 0 ≤ h1 % 24 ∧ h1 % 24 < 24 := by omega
  have r2 : 0 ≤ min1 % 60 ∧ min1 % 60 < 60 := by omega
  have r3 : 0 ≤ s1 % 60 ∧ s1 % 60 < 60 := by omega
  have r4 : 0 ≤ ns % 1000000000 ∧ ns % 1000000000 < 1000000000 := by omega
  have r5 : 0 ≤ m1 % 12 ∧ m1 % 12 < 12 := by omega
  generalize h1 % 24 = h2 at *
  generalize min1 % 60 = min2 at *
  generalize s1 % 60 = s2 at *
  generalize ns % 1000000000 = n2 at *
  rw [small (x := 1 + m1 % 12) (by omega) (by omega), raw_first _ _ _ (by omega) (by omega), Int.add_comm 1 (m1 % 12)]
  generalize m1 % 12 + 1 = m2 at *
  have r6 : 0 ≤ (first y1 m2 + d1) % 18446744073709551616 ∧ (first y1 m2 + d1) % 18446744073709551616 < 18446744073709551616 := by omega
  generalize (first y1 m2 + d1) % 18446744073709551616 = D at *
  have w32 : (BitVec.ofInt 32 n2).toInt = n2 := by rw [BitVec.toInt_ofInt, Int.bmod_def]; omega
  rw [w32, small (x := h2 * 3600) (by omega) (by omega), small (x := min2 * 60) (by omega) (by omega), small (x := h2 * 3600 + min2 * 60) (by omega) (by omega),
    small (x := h2 * 3600 + min2 * 60 + s2) (by omega) (by omega), raw_unix _ _ r6, raw_shift]
  unfold Callee2.implementation
  rw [made _ _ 2 r4, made _ _ 2 r4, raw_second, raw_second, raw_zone _ _ _ (wrap64_range _) r4, raw_zone _ _ _ (wrap64_range _) r4]
  rw [← Int.add_assoc, ← Int.add_assoc]
  by_cases b : l = 1
  · simp only [b, ne_eq, not_true_eq_false, if_false, if_true]
    congr 6; omega
  · simp only [b, ne_eq, not_false_eq_true, if_false, if_true]
    congr 6; omega

theorem Source.AddDate.proved (t : T) (y m d : Int) (h : Valid t) (_ : InRange y) (_ : InRange m) (_ : InRange d) :
    Source.AddDate.implementation t y m d = addDate t y m d := by
  unfold Source.AddDate.implementation addDate
  rw [show Callee0.implementation t = _ from Source.ToDate.proved t h, show Callee1.implementation t = _ from Source.Clock.proved t h]
  unfold date clock
  have r : 0 ≤ clockOf t (offset t) ∧ clockOf t (offset t) < 86400 := by unfold clockOf; omega
  have n : 0 ≤ nanosecond t ∧ nanosecond t < 1000000000 := ⟨by unfold nanosecond; omega, h.1⟩
  have l : Callee3.implementation t = if t.«f_loc» = 0 then 1 else t.«f_loc» := by
    unfold Callee3.implementation; repeat' split
    all_goals first | rfl | contradiction
  dsimp only
  rw [l, show Callee2.implementation t = nanosecond t from raw_nsec t]
  have := Source.Date.proved (wrap64 (yearOf (dayNumber t (offset t)) + y)) (wrap64 (monthOf (dayNumber t (offset t)) + m)) (wrap64 (dayOf (dayNumber t (offset t)) + d))
    (clockOf t (offset t) / 3600) (clockOf t (offset t) % 3600 / 60) (clockOf t (offset t) % 60) (nanosecond t) (if t.«f_loc» = 0 then 1 else t.«f_loc»)
    (wrap64_range _) (wrap64_range _) (wrap64_range _)
    (by unfold InRange; omega) (by unfold InRange; omega) (by unfold InRange; omega) (by unfold InRange; omega)
  simp only [show ∀ x, (BitVec.ofInt 64 x).toInt = wrap64 x from fun _ => rfl]
  rw [show Callee4.implementation _ _ _ _ _ _ _ _ = _ from this, show nano t = nanosecond t from hide_eq _]
  cases makeDate _ _ _ _ _ _ _ _ <;> rfl
