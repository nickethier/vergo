/- What a proof needs to know about the short definitions in internal/core/Dates.lean.
   TIME stands for the Lean structure of time.Time. -/
namespace RuleTimes

open Vergo.Time

/-! The definitions in a model are the ones in rule_calendar.lean. -/
theorem first_is (y m : Int) : first y m = RuleCalendar.first y m := hide_eq _
theorem yearOf_is (d : Int) : yearOf d = RuleCalendar.yearOf d := hide_eq _
theorem monthOf_is (d : Int) : monthOf d = RuleCalendar.monthOf d := hide_eq _
theorem dayOf_is (d : Int) : dayOf d = RuleCalendar.dayOf d := hide_eq _
theorem yearDayOf_is (d : Int) : yearDayOf d = RuleCalendar.yearDayOf d := by
  unfold yearDayOf RuleCalendar.yearDayOf; rw [first_is, yearOf_is]
theorem dateSeconds_is (y m d h min s ns : Int) : dateSeconds y m d h min s ns = RuleCalendar.dateSeconds y m d h min s ns := by
  unfold dateSeconds; simp only [first_is]; rfl

open Lean Elab in
/-- Say a theorem in rule_calendar.lean about the definitions in this model. -/
elab "calendar_fact " n:ident : command => Command.liftTermElabM do
  let fact ← getConstInfo (`RuleCalendar ++ n.getId)
  let type := fact.type.replace fun
    | .const (.str `RuleCalendar f) _ => some (mkConst (`Vergo.Time ++ .mkSimple f))
    | _ => none
  let c := mkCIdent fact.name
  let proof ← Term.elabTermEnsuringType (← `(by
    try simp only [first_is, yearOf_is, monthOf_is, dayOf_is, yearDayOf_is, dateSeconds_is]
    exact @$c)) type
  Term.synthesizeSyntheticMVarsNoPostponing
  addDecl (.thmDecl { name := (← getCurrNamespace) ++ n.getId, levelParams := [], type, value := ← instantiateMVars proof })

calendar_fact split
calendar_fact first_bounds
calendar_fact date_facts
calendar_fact date_of
calendar_fact first_day
calendar_fact date_before
calendar_fact year_day
calendar_fact year_day_facts
calendar_fact same_date
calendar_fact same_first
calendar_fact dateSeconds_plain

theorem tmod_range {x n : Int} (h : 0 < n) : -n < x.tmod n ∧ x.tmod n < n := by
  refine ⟨?_, Int.tmod_lt_of_pos x h⟩
  have := Int.tmod_lt_of_pos (-x) h
  rw [Int.neg_tmod] at this; omega

theorem wrap64_small {x : Int} (h : -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807) : wrap64 x = x := by
  unfold wrap64; rw [BitVec.toInt_ofInt, Int.bmod_def]; omega

theorem word_small {n : Nat} (h : n < 9223372036854775808) : (BitVec.ofNat 64 n).toInt = n := by
  rw [BitVec.toInt_ofNat', Int.bmod_def]; omega

theorem word_wrap (x : Int) : (BitVec.ofInt 64 x).toInt = (x + 9223372036854775808) % 18446744073709551616 - 9223372036854775808 := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]; omega

/-! Lean can compute with these. -/
theorem first_eq (y m : Int) : first y m = (146097 * ((y - (if m < 3 then 1 else 0) + 292277022400) % 18446744073709551616 / 100)) % 18446744073709551616 / 4
    + 1461 * ((y - (if m < 3 then 1 else 0) + 292277022400) % 18446744073709551616 % 100) / 4
    + (979 * (if m < 3 then m + 12 else m) - 2919) / 32 - 1 := hide_eq _
theorem date_eq (d : Int) : yearOf d = century d * 100 - 292277022400 + rest d / 1461 + (if 306 ≤ marchDay d then 1 else 0) ∧
    monthOf d = (2141 * marchDay d + 197913) / 65536 - (if 306 ≤ marchDay d then 12 else 0) ∧
    dayOf d = (2141 * marchDay d + 197913) % 65536 / 2141 + 1 := ⟨hide_eq _, hide_eq _, hide_eq _⟩

theorem seconds_total {t : TIME} (h : Valid t) :
    seconds t = (total t / 1000000000 + 9223371966606163200) % 18446744073709551616 := by
  have a := h.1
  have b : 0 ≤ nanosecond t := by unfold nanosecond; omega
  unfold seconds; rw [hide_eq, show second t = total t / 1000000000 by rw [total_eq]; omega]

theorem seconds_range (t : TIME) : 0 ≤ seconds t ∧ seconds t < 18446744073709551616 := by
  unfold seconds; rw [hide_eq]; omega

/-- The day and the time of day that belong to a moment. -/
theorem day_facts {t : TIME} (h : Valid t) : 0 ≤ clockOf t ∧ clockOf t < 86400 ∧ 0 ≤ dayNumber t ∧ dayNumber t < 213503982334602 ∧
    (total t / 1000000000 + 9223371966606163200) % 18446744073709551616 = dayNumber t * 86400 + clockOf t := by
  have := seconds_total h
  unfold clockOf dayNumber; omega

theorem day_range {t : TIME} (v : Valid t) : 0 ≤ dayNumber t ∧ dayNumber t < 213503982334602 :=
  ⟨(day_facts v).2.2.1, (day_facts v).2.2.2.1⟩

theorem day_near {t : TIME} (v : Valid t)
    (h : -9223371966606163200000000000 ≤ total t ∧ total t < 9223372107103388416000000000) :
    0 ≤ clockOf t ∧ clockOf t < 86400 ∧ 0 ≤ dayNumber t ∧ dayNumber t < 213503982334602 ∧
    (dayNumber t * 86400 + clockOf t - 9223371966606163200) * 1000000000 ≤ total t ∧
    total t < (dayNumber t * 86400 + clockOf t - 9223371966606163199) * 1000000000 := by
  have := day_facts v; omega

/-- The day and the time of day of a date that code made. -/
theorem day_made {t : TIME} (v : Valid t) {d c n : Int} (e : total t = (d * 86400 + c - 9223371966606163200) * 1000000000 + n)
    (h : (0 ≤ c ∧ c < 86400) ∧ (0 ≤ n ∧ n < 1000000000) ∧ 0 ≤ d ∧ d < 213503982334601) : dayNumber t = d ∧ clockOf t = c := by
  have := day_near v (by omega); omega


theorem utcDate_loc (y m d h min s ns : Int) : (utcDate y m d h min s ns).«f_loc» = 0 := rfl

theorem utcDate_facts {y m d h min s ns : Int} (hy : InRange y) (hm : InRange m) (hd : InRange d) (hh : InRange h)
    (hmin : InRange min) (hs : InRange s) (hns : InRange ns) :
    Valid (utcDate y m d h min s ns) ∧ ¬ mono (utcDate y m d h min s ns) ∧
    total (utcDate y m d h min s ns) = wrap64 (dateSeconds y m d h min s ns - 9223371966606163200) * 1000000000 + ns % 1000000000 := by
  have r := wrap64_range (dateSeconds y m d h min s ns - 9223371966606163200)
  unfold InRange at r
  unfold utcDate; rw [hide_eq, if_pos ⟨hy, hm, hd, hh, hmin, hs, hns⟩]
  exact ⟨valid_wall (by omega), mono_wall _, total_wall _⟩

theorem utcDate_plain {y m d h min s ns : Int} (k : (-100000000000 ≤ y ∧ y ≤ 100000000000) ∧ (-100000000000 ≤ m ∧ m ≤ 100000000000) ∧
    (-1000000000000 ≤ d ∧ d ≤ 1000000000000) ∧ (-1000000000000 ≤ h ∧ h ≤ 1000000000000) ∧
    (-1000000000000 ≤ min ∧ min ≤ 1000000000000) ∧ (-1000000000000 ≤ s ∧ s ≤ 1000000000000) ∧
    (-9223372036854775808 ≤ ns ∧ ns ≤ 9223372036854775807)) :
    Valid (utcDate y m d h min s ns) ∧ ¬ mono (utcDate y m d h min s ns) ∧
    total (utcDate y m d h min s ns) =
      ((first (y + (m - 1) / 12) ((m - 1) % 12 + 1) + d) * 86400 + h * 3600 + min * 60 + s - 9223371966606163200) * 1000000000 + ns := by
  have ⟨k1, k2, k3, k4, k5, k6, k7⟩ := k
  have w := dateSeconds_plain k1 k2 k3 k4 k5 k6 k7
  have ⟨v, n, t⟩ := utcDate_facts (y := y) (m := m) (d := d) (h := h) (min := min) (s := s) (ns := ns) (by unfold InRange; omega) (by unfold InRange; omega)
    (by unfold InRange; omega) (by unfold InRange; omega) (by unfold InRange; omega) (by unfold InRange; omega) (by unfold InRange; omega)
  refine ⟨v, n, ?_⟩
  rw [t, w]; omega

/-- The same for a month that is in range. -/
theorem utcDate_month {y m d h min s ns : Int} (k : (-100000000000 ≤ y ∧ y ≤ 100000000000) ∧ (1 ≤ m ∧ m ≤ 12) ∧
    (-1000000000000 ≤ d ∧ d ≤ 1000000000000) ∧ (-1000000000000 ≤ h ∧ h ≤ 1000000000000) ∧
    (-1000000000000 ≤ min ∧ min ≤ 1000000000000) ∧ (-1000000000000 ≤ s ∧ s ≤ 1000000000000) ∧
    (-9223372036854775808 ≤ ns ∧ ns ≤ 9223372036854775807)) :
    Valid (utcDate y m d h min s ns) ∧ ¬ mono (utcDate y m d h min s ns) ∧
    total (utcDate y m d h min s ns) =
      ((first y m + d) * 86400 + h * 3600 + min * 60 + s - 9223371966606163200) * 1000000000 + ns := by
  have ⟨k1, k2, k3⟩ := k
  have p := utcDate_plain (m := m) ⟨k1, ⟨by omega, by omega⟩, k3⟩
  rwa [show y + (m - 1) / 12 = y by omega, show (m - 1) % 12 + 1 = m by omega] at p

end RuleTimes
