/- Facts about the calendar in internal/core/Dates.lean: how a year, a month and a
   day relate to a number of days. They need nothing of the model, so Vergo compiles
   them once. date_facts.lean says them about the definitions in a model. -/
namespace RuleCalendar

theorem table : ∀ a : Fin 366, let a : Int := a.val
    3 ≤ (2141*a+197913)/65536 ∧ (2141*a+197913)/65536 ≤ 14 ∧ 0 ≤ (2141*a+197913)%65536/2141 ∧ (2141*a+197913)%65536/2141 ≤ 30 ∧
    (306 ≤ a ↔ 13 ≤ (2141*a+197913)/65536) ∧ (979*((2141*a+197913)/65536)-2919)/32 + (2141*a+197913)%65536/2141 = a := by decide +kernel
theorem table' {a : Int} (h : 0 ≤ a) (k : a < 366) : 
    3 ≤ (2141*a+197913)/65536 ∧ (2141*a+197913)/65536 ≤ 14 ∧ 0 ≤ (2141*a+197913)%65536/2141 ∧ (2141*a+197913)%65536/2141 ≤ 30 ∧
    (306 ≤ a ↔ 13 ≤ (2141*a+197913)/65536) ∧ (979*((2141*a+197913)/65536)-2919)/32 + (2141*a+197913)%65536/2141 = a := by
  have := table ⟨a.toNat, by omega⟩
  simpa only [Int.toNat_of_nonneg h] using this

theorem quarter {n x r : Int} (h : 4 * n + 3 = x + r) : r / 4 = n - x / 4 := by omega

theorem split (d : Int) (h : 0 ≤ d) (k : d < 213503982334602) : 0 ≤ century d ∧ century d < 5845580000 ∧ 0 ≤ rest d / 1461 ∧ rest d / 1461 < 100 ∧ 
    0 ≤ marchDay d ∧ marchDay d < 366 ∧ 146097 * century d / 4 + 1461 * (rest d / 1461) / 4 + marchDay d = d := by
  have c : 0 ≤ century d ∧ century d < 5845580000 := by unfold century; omega
  have r : rest d = 4 * (d - 146097 * century d / 4) + 3 := by
    have : 4 * d + 3 = 146097 * century d + (4 * d + 3) % 146097 := by unfold century; omega
    have := quarter this
    unfold rest; omega
  have r' : 0 ≤ rest d ∧ rest d < 146100 := by unfold rest; omega
  have m := quarter (show 4 * (d - 146097 * century d / 4) + 3 = 1461 * (rest d / 1461) + rest d % 1461 by omega)
  unfold marchDay
  exact ⟨c.1, c.2, by omega, by omega, by omega, by omega, by omega⟩

theorem date_first {d : Int} (h : 0 ≤ d) (k : d < 213503982334602) :
    1 ≤ monthOf d ∧ monthOf d ≤ 12 ∧ 1 ≤ dayOf d ∧ dayOf d ≤ 31 ∧ first (yearOf d) (monthOf d) + dayOf d = d := by
  have ⟨a1, a2, a3, a4, a5, a6, a7⟩ := split d h k
  have ⟨b1, b2, b0, b3, b4, b5⟩ := table' a5 a6
  unfold monthOf dayOf yearOf
  generalize marchDay d = a at *
  generalize (2141*a+197913)%65536/2141 = md at *
  generalize (2141*a+197913)/65536 = am at *
  generalize rest d / 1461 = cy at *
  generalize century d = c at *
  by_cases j : 306 ≤ a
  · have := b4.mp j
    simp only [if_pos j]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    unfold first
    simp only [if_pos (show am - 12 < 3 by omega)]
    rw [show am - 12 + 12 = am by omega, show (c * 100 - 292277022400 + cy + 1 - 1 + 292277022400) % 18446744073709551616 = c*100+cy by omega,
      show (c*100+cy)/100 = c by omega, show (c*100+cy)%100 = cy by omega, show 146097*c % 18446744073709551616 = 146097*c by omega]
    omega
  · have : ¬ 13 ≤ am := fun x => j (b4.mpr x)
    simp only [if_neg j]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    unfold first
    simp only [if_neg (show ¬ am - 0 < 3 by omega)]
    rw [show am - 0 = am by omega, show (c * 100 - 292277022400 + cy + 0 - 0 + 292277022400) % 18446744073709551616 = c*100+cy by omega,
      show (c*100+cy)/100 = c by omega, show (c*100+cy)%100 = cy by omega, show 146097*c % 18446744073709551616 = 146097*c by omega]
    omega

theorem months : ∀ m : Fin 12, let m : Int := m.val + 1
   let a := (979 * (if m < 3 then m + 12 else m) - 2919) / 32
   2400*a - 12*6120 + 0 = 2400*a - 73440 ∧ 0 ≤ a ∧ a ≤ 337 ∧ (m < 3 ↔ 306 ≤ a) ∧
   ∀ d : Fin 28, (2141*(a + d.val)+197913)/65536 = (if m < 3 then m + 12 else m) ∧ (2141*(a+d.val)+197913)%65536/2141 = d.val := by decide +kernel

theorem date_unique {y m d : Int} (hy : -292277022399 ≤ y) (ky : y ≤ 1000000000000) (hm : 1 ≤ m) (km : m ≤ 12) (hd : 1 ≤ d) (kd : d ≤ 28) :
    yearOf (first y m + d) = y ∧ monthOf (first y m + d) = m ∧ dayOf (first y m + d) = d := by
  have ⟨_, a1, a2, a3, t⟩ := months ⟨(m-1).toNat, by omega⟩
  have ⟨t1, t2⟩ := t ⟨(d-1).toNat, by omega⟩
  dsimp only at a1 a2 a3 t1 t2
  simp only [show ((m-1).toNat : Int) + 1 = m by omega, show ((d-1).toNat : Int) = d - 1 by omega] at a1 a2 a3 t1 t2
  clear t
  generalize e : first y m + d = n
  unfold first at e
  generalize (979 * (if m < 3 then m + 12 else m) - 2919) / 32 = a at *
  rw [show (y - (if m < 3 then 1 else 0) + 292277022400) % 18446744073709551616 = y - (if m < 3 then 1 else 0) + 292277022400 by split <;> omega] at e
  have b : 0 ≤ y - (if m < 3 then 1 else 0) + 292277022400 ∧ y - (if m < 3 then 1 else 0) + 292277022400 < 1300000000000 := by split <;> omega
  generalize g : y - (if m < 3 then 1 else 0) + 292277022400 = z at *
  have c1 : z = z / 100 * 100 + z % 100 := by omega
  have c2 : 0 ≤ z % 100 ∧ z % 100 < 100 := by omega
  have c3 : 0 ≤ z / 100 ∧ z / 100 < 13000000000 := by omega
  generalize z / 100 = c at *
  generalize z % 100 = cy at *
  rw [show 146097 * c % 18446744073709551616 = 146097 * c by omega] at e
  have r : 0 ≤ 1461 * cy / 4 + a + (d - 1) ∧ 1461 * cy / 4 + a + (d - 1) ≤ 36523 := by omega
  have r1 : century n = c := by unfold century; omega
  have r2 : rest n = 4 * (n - 146097 * c / 4) + 3 := by
    have := quarter (show 4 * n + 3 = 146097 * c + (4 * n + 3) % 146097 by unfold century at r1; omega)
    unfold rest; omega
  have r5 : rest n = 4 * (1461 * cy / 4 + a + (d - 1)) + 3 := by omega
  have r3 : rest n / 1461 = cy := by omega
  have r4 : marchDay n = a + (d - 1) := by
    have := quarter (show 4 * (1461 * cy / 4 + a + (d - 1)) + 3 = 1461 * cy + rest n % 1461 by omega)
    unfold marchDay; omega
  unfold yearOf monthOf dayOf
  rw [r1, r3, r4, t1, t2]
  by_cases s : m < 3
  · have := a3.mp s; simp only [if_pos s, if_pos (show 306 ≤ a + (d-1) by omega)] at *; omega
  · have : ¬ 306 ≤ a := fun x => s (a3.mpr x)
    have : a ≤ 275 := by
      have : (m < 3 ↔ 306 ≤ a) := a3
      omega
    simp only [if_neg s, if_neg (show ¬ 306 ≤ a + (d-1) by omega)] at *; omega


theorem bounds : ∀ m : Fin 12, let m : Int := m.val + 1
    let a := (979 * (if m < 3 then m + 12 else m) - 2919) / 32 - (if m < 3 then 365 else 0)
    146097 * m - 438300 ≤ 4800 * a ∧ 4800 * a ≤ 146097 * m - 426500 := by decide +kernel

/-- Close enough to tell that a number does not overflow. -/
theorem first_near {y m : Int} (hy : 0 ≤ y - (if m < 3 then 1 else 0) + 292277022400) (ky : y ≤ 1000000000000) (hm : 1 ≤ m) (km : m ≤ 12) :
    1753164 * (y + 292277022400) + 146097 * m - 450300 ≤ 4800 * first y m ∧
    4800 * first y m ≤ 1753164 * (y + 292277022400) + 146097 * m - 420000 := by
  have ⟨_, a1, a2, a3, _⟩ := months ⟨(m-1).toNat, by omega⟩
  have b := bounds ⟨(m-1).toNat, by omega⟩
  dsimp only at a1 a2 a3 b
  simp only [show ((m-1).toNat : Int) + 1 = m by omega] at a1 a2 a3 b
  unfold first
  rw [show (y - (if m < 3 then 1 else 0) + 292277022400) % 18446744073709551616 = y - (if m < 3 then 1 else 0) + 292277022400 by split at hy <;> split <;> omega]
  generalize (979 * (if m < 3 then m + 12 else m) - 2919) / 32 = a at *
  have z : 0 ≤ y - (if m < 3 then 1 else 0) + 292277022400 ∧ y - (if m < 3 then 1 else 0) + 292277022400 < 1300000000000 := ⟨hy, by split <;> omega⟩
  have c : ∀ z : Int, 0 ≤ z → z < 1300000000000 → 1753164 * z - 7200 ≤ 4800 * (146097 * (z / 100) % 18446744073709551616 / 4 + 1461 * (z % 100) / 4) ∧
      4800 * (146097 * (z / 100) % 18446744073709551616 / 4 + 1461 * (z % 100) / 4) ≤ 1753164 * z + 3600 := by
    intro z _ _
    rw [show 146097 * (z / 100) % 18446744073709551616 = 146097 * (z / 100) by omega]
    omega
  have := c _ z.1 z.2
  by_cases s : m < 3
  · simp only [if_pos s] at *; omega
  · simp only [if_neg s] at *; omega

theorem first_bounds {y m : Int} (h : -292277022399 ≤ y ∧ y ≤ 1000000000000 ∧ 1 ≤ m ∧ m ≤ 12) :
    1753164 * (y + 292277022400) + 146097 * m - 450300 ≤ 4800 * first y m ∧
    4800 * first y m ≤ 1753164 * (y + 292277022400) + 146097 * m - 420000 :=
  first_near (by split <;> omega) h.2.1 h.2.2.1 h.2.2.2

/-- What a proof uses about the date of a day. -/
theorem date_facts {d : Int} (h : 0 ≤ d ∧ d < 213503982334602) :
    1 ≤ monthOf d ∧ monthOf d ≤ 12 ∧ 1 ≤ dayOf d ∧ dayOf d ≤ 31 ∧ first (yearOf d) (monthOf d) + dayOf d = d ∧
    1753164 * (yearOf d + 292277022400) + 146097 * monthOf d - 450300 ≤ 4800 * (d - dayOf d) ∧
    4800 * (d - dayOf d) ≤ 1753164 * (yearOf d + 292277022400) + 146097 * monthOf d - 420000 := by
  have ⟨a, b, c, e, f⟩ := date_first h.1 h.2
  have ⟨a1, a2, a3, a4, a5, a6, _⟩ := split d h.1 h.2
  have ⟨b1, b2, _, _, b4, _⟩ := table' a5 a6
  have z : 0 ≤ yearOf d - (if monthOf d < 3 then 1 else 0) + 292277022400 ∧ yearOf d ≤ 1000000000000 := by
    unfold yearOf monthOf
    by_cases j : 306 ≤ marchDay d
    · have := b4.mp j; simp only [if_pos j]; rw [if_pos (by omega)]; omega
    · have : ¬ _ := fun x => j (b4.mpr x)
      simp only [if_neg j]; rw [if_neg (by omega)]; omega
  have ⟨g, i⟩ := first_near z.1 z.2 a b
  refine ⟨a, b, c, e, f, ?_, ?_⟩ <;> omega

/-- The date of a day that is one of the first 28 of a month. -/
theorem date_of {y m d : Int} (h : (-292277022399 ≤ y ∧ y ≤ 1000000000000 ∧ 1 ≤ m ∧ m ≤ 12) ∧ 1 ≤ d - first y m ∧ d - first y m ≤ 28) :
    yearOf d = y ∧ monthOf d = m ∧ dayOf d = d - first y m := by
  have := date_unique h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2 h.2.1 h.2.2
  rwa [show first y m + (d - first y m) = d by omega] at this

/-- The day that a date names is that day. -/
theorem first_day {d : Int} (h : 0 ≤ d ∧ d < 213503982334602) : first (yearOf d) (monthOf d) + dayOf d = d ∧
    ∀ k, first (yearOf d) (monthOf d) + (dayOf d + k) = d + k := by
  have := date_facts h; exact ⟨by omega, fun k => by omega⟩

theorem steps : ∀ a : Fin 365, let a : Int := a.val
    (2141*(a+1)+197913)%65536/2141 = 0 → (2141*(a+1)+197913)/65536 = (2141*a+197913)/65536 + 1 ∧ 27 ≤ (2141*a+197913)%65536/2141 := by decide +kernel

/-- The day before the first of a month. -/
theorem day_before {d : Int} (h : 0 ≤ d) (k : d + 1 < 213503982334602) (one : dayOf (d + 1) = 1) :
    yearOf d = (if monthOf (d + 1) = 1 then yearOf (d + 1) - 1 else yearOf (d + 1)) ∧
    monthOf d = (if monthOf (d + 1) = 1 then 12 else monthOf (d + 1) - 1) ∧ 28 ≤ dayOf d := by
  have ⟨_, _, a3, a4, a5, a6, _⟩ := split d h (by omega)
  have ⟨_, _, c3, c4, c5, c6, _⟩ := split (d + 1) (by omega) k
  have ⟨b1, b2, _, _, b4, _⟩ := table' a5 a6
  have ⟨e1, e2, _, _, e4, _⟩ := table' c5 c6
  have move : century (d + 1) * 100 + rest (d + 1) / 1461 = century d * 100 + rest d / 1461 ∧ marchDay (d + 1) = marchDay d + 1 ∨
      century (d + 1) * 100 + rest (d + 1) / 1461 = century d * 100 + rest d / 1461 + 1 ∧ marchDay (d + 1) = 0 ∧ 364 ≤ marchDay d := by
    unfold marchDay
    have : century (d + 1) = century d ∧ rest (d + 1) = rest d + 4 ∨ century (d + 1) = century d + 1 ∧ rest (d + 1) = 3 ∧ 146095 ≤ rest d ∧ rest d < 146100 := by
      unfold century rest
      by_cases s : (4 * d + 3) % 146097 + 4 < 146097
      · left; rw [show 4 * (d + 1) + 3 = 4 * d + 3 + 4 by omega]
        generalize 4 * d + 3 = x at *
        have : (x + 4) / 146097 = x / 146097 ∧ (x + 4) % 146097 = x % 146097 + 4 := by omega
        rw [this.1, this.2]; omega
      · right; rw [show 4 * (d + 1) + 3 = 4 * d + 3 + 4 by omega]
        generalize 4 * d + 3 = x at *
        have : (x + 4) / 146097 = x / 146097 + 1 ∧ (x + 4) % 146097 = x % 146097 + 4 - 146097 := by omega
        rw [this.1, this.2]; omega
    rcases this with ⟨p, q⟩ | ⟨p, q, r⟩
    · rw [p, q]; generalize rest d = x at *; omega
    · rw [p, q]; generalize rest d = x at *; omega
  unfold yearOf monthOf dayOf at *
  generalize marchDay (d + 1) = a' at *
  generalize marchDay d = a at *
  rcases move with ⟨y, rfl⟩ | ⟨y, rfl, l⟩
  · have := steps ⟨a.toNat, by omega⟩
    dsimp only at this
    rw [Int.toNat_of_nonneg a5] at this
    have ⟨s1, s2⟩ := this (by omega)
    generalize (2141 * (a + 1) + 197913) / 65536 = m' at *
    generalize (2141 * a + 197913) / 65536 = m at *
    generalize (2141 * a + 197913) % 65536 / 2141 = n at *
    by_cases j : 306 ≤ a
    · have := b4.mp j
      simp only [if_pos j, if_pos (show 306 ≤ a + 1 by omega)]
      rw [if_neg (by omega), if_neg (by omega)]; omega
    · have nj : ¬ 13 ≤ m := fun x => j (b4.mpr x)
      simp only [if_neg j]
      by_cases i : 306 ≤ a + 1
      · have := e4.mp i
        simp only [if_pos i]; rw [if_pos (by omega), if_pos (by omega)]; omega
      · simp only [if_neg i]; rw [if_neg (by omega), if_neg (by omega)]; omega
  · have : a = 364 ∨ a = 365 := by omega
    rcases this with rfl | rfl
    · simp; omega
    · simp; omega

/-- The day before the first of a month, as in time.Date(y, m, 0, ...). -/
theorem date_before {y m d : Int} (h : (-292277022300 ≤ y ∧ y ≤ 200000000000 ∧ 1 ≤ m ∧ m ≤ 12) ∧ d = first y m) :
    yearOf d = (if m = 1 then y - 1 else y) ∧ monthOf d = (if m = 1 then 12 else m - 1) ∧ 28 ≤ dayOf d ∧ dayOf d ≤ 31 := by
  obtain ⟨⟨h1, h2, h3, h4⟩, rfl⟩ := h
  have ⟨b1, b2⟩ := first_bounds (y := y) (m := m) ⟨by omega, by omega, h3, h4⟩
  have ⟨u1, u2, u3⟩ := date_unique (y := y) (m := m) (d := 1) (by omega) (by omega) h3 h4 (by omega) (by omega)
  have := day_before (d := first y m) (by omega) (by omega) u3
  rw [u1, u2] at this
  exact ⟨this.1, this.2.1, this.2.2, (date_facts (d := first y m) (by omega)).2.2.2.1⟩

theorem year_day (d : Int) (h : 0 ≤ d) (k : d < 213503982334602) :
    yearDayOf d = marchDay d + 60 + (if ¬ 306 ≤ marchDay d ∧ rest d / 1461 % 4 = 0 ∧ (rest d / 1461 ≠ 0 ∨ century d % 4 = 0) then 1 else 0)
      - 365 * (if 306 ≤ marchDay d then 1 else 0) := by
  have ⟨a1, a2, a3, a4, a5, a6, a7⟩ := split d h k
  unfold yearDayOf first yearOf
  generalize marchDay d = a at *
  generalize rest d / 1461 = y at *
  generalize century d = c at *
  by_cases j : 306 ≤ a
  · rw [if_neg (by omega)]
    simp only [if_pos j, if_pos (show (1:Int) < 3 by decide)]
    rw [show (c * 100 - 292277022400 + y + 1 - 1 + 292277022400) % 18446744073709551616 = c*100+y by omega,
      show (c*100+y)/100 = c by omega, show (c*100+y)%100 = y by omega, show 146097*c % 18446744073709551616 = 146097*c by omega]
    omega
  · simp only [if_neg j, if_pos (show (1:Int) < 3 by decide)]
    by_cases z : y = 0
    · subst z
      by_cases o : c = 0
      · subst o; rw [if_pos (by omega)]; simp; omega
      · rw [if_neg (by omega)]
        rw [show (c * 100 - 292277022400 + 0 + 0 - 1 + 292277022400) % 18446744073709551616 = (c-1)*100+99 by omega,
          show ((c-1)*100+99)/100 = c-1 by omega, show ((c-1)*100+99)%100 = 99 by omega, show 146097*(c-1) % 18446744073709551616 = 146097*(c-1) by omega,
          show 146097 * (c-1) / 4 = 36524 * (c-1) + (c-1) / 4 by omega]
        rw [show 146097 * c / 4 = 36524 * c + c / 4 by omega] at a7
        split <;> omega
    · rw [if_neg (by omega)]
      rw [show (c * 100 - 292277022400 + y + 0 - 1 + 292277022400) % 18446744073709551616 = c*100+(y-1) by omega,
        show (c*100+(y-1))/100 = c by omega, show (c*100+(y-1))%100 = y-1 by omega, show 146097*c % 18446744073709551616 = 146097*c by omega,
        show 1461 * (y-1) / 4 = 365 * (y-1) + (y-1) / 4 by omega]
      rw [show 1461 * y / 4 = 365 * y + y / 4 by omega] at a7
      split <;> omega

theorem year_day_facts {d : Int} (h : 306 ≤ d ∧ d < 213503982334602) : 1 ≤ d - first (yearOf d) 1 ∧ d - first (yearOf d) 1 ≤ 366 := by
  have y := year_day d (by omega) h.2
  have ⟨_, _, _, _, a, b, _⟩ := split d (by omega) h.2
  unfold yearDayOf at y; rw [if_neg (by omega)] at y; rw [y]
  by_cases j : 306 ≤ marchDay d
  · simp only [if_pos j]; rw [if_neg fun x => x.1 j]; omega
  · simp only [if_neg j]; split <;> omega

theorem same_date {d e : Int} (h : d = e) : yearOf d = yearOf e ∧ monthOf d = monthOf e ∧ dayOf d = dayOf e := by
  rw [h]; exact ⟨rfl, rfl, rfl⟩

theorem same_first {y m z n : Int} (h : y = z ∧ m = n) : first y m = first z n := by rw [h.1, h.2]

/-- Without overflow, the carries cancel. -/
theorem dateSeconds_plain {y m d h min s ns : Int} (hy : -100000000000 ≤ y ∧ y ≤ 100000000000) (hm : -100000000000 ≤ m ∧ m ≤ 100000000000)
    (hd : -1000000000000 ≤ d ∧ d ≤ 1000000000000) (hh : -1000000000000 ≤ h ∧ h ≤ 1000000000000)
    (hmin : -1000000000000 ≤ min ∧ min ≤ 1000000000000) (hs : -1000000000000 ≤ s ∧ s ≤ 1000000000000)
    (hns : -9223372036854775808 ≤ ns ∧ ns ≤ 9223372036854775807) :
    wrap64 (dateSeconds y m d h min s ns - 9223371966606163200) =
      (first (y + (m - 1) / 12) ((m - 1) % 12 + 1) + d) * 86400 + h * 3600 + min * 60 + s + ns / 1000000000 - 9223371966606163200 := by
  have w : ∀ {x : Int}, -9223372036854775808 ≤ x → x ≤ 9223372036854775807 → wrap64 x = x := by
    intro x _ _; unfold wrap64; rw [BitVec.toInt_ofInt, Int.bmod_def]; omega
  unfold dateSeconds
  simp only [w (x := m - 1) (by omega) (by omega), w (x := y + (m - 1) / 12) (by omega) (by omega),
    w (x := s + ns / 1000000000) (by omega) (by omega), w (x := min + (s + ns / 1000000000) / 60) (by omega) (by omega),
    w (x := h + (min + (s + ns / 1000000000) / 60) / 60) (by omega) (by omega),
    w (x := d + (h + (min + (s + ns / 1000000000) / 60) / 60) / 24) (by omega) (by omega)]
  have ⟨a, b⟩ := first_bounds (y := y + (m - 1) / 12) (m := (m - 1) % 12 + 1) ⟨by omega, by omega, by omega, by omega⟩
  generalize first (y + (m - 1) / 12) ((m - 1) % 12 + 1) = f at *
  have e1 : (s + ns / 1000000000) / 60 * 60 + (s + ns / 1000000000) % 60 = s + ns / 1000000000 := by omega
  have c1 : -100000000000 ≤ (s + ns / 1000000000) / 60 ∧ (s + ns / 1000000000) / 60 ≤ 100000000000 := by omega
  have g1 : 0 ≤ (s + ns / 1000000000) % 60 ∧ (s + ns / 1000000000) % 60 < 60 := by omega
  generalize (s + ns / 1000000000) / 60 = s1 at *
  generalize (s + ns / 1000000000) % 60 = s2 at *
  have e2 : (min + s1) / 60 * 60 + (min + s1) % 60 = min + s1 := by omega
  have c2 : -100000000000 ≤ (min + s1) / 60 ∧ (min + s1) / 60 ≤ 100000000000 := by omega
  have g2 : 0 ≤ (min + s1) % 60 ∧ (min + s1) % 60 < 60 := by omega
  generalize (min + s1) / 60 = m1 at *
  generalize (min + s1) % 60 = m2 at *
  have e3 : (h + m1) / 24 * 24 + (h + m1) % 24 = h + m1 := by omega
  have c3 : -100000000000 ≤ (h + m1) / 24 ∧ (h + m1) / 24 ≤ 100000000000 := by omega
  have g3 : 0 ≤ (h + m1) % 24 ∧ (h + m1) % 24 < 24 := by omega
  generalize (h + m1) / 24 = h1 at *
  generalize (h + m1) % 24 = h2 at *
  rw [show (f + (d + h1)) % 18446744073709551616 = f + (d + h1) by omega, w (by omega) (by omega)]
  omega

end RuleCalendar
