/- Facts about the short definitions in internal/core/Times.lean. TIME stands for the
   Lean structure of time.Time. The proofs of rules about times include them, and
   TestTimeSource uses them to prove that the definitions match Go's source. -/
namespace RuleTimes

open Vergo.Time

theorem mono_sec {t : TIME} (m : mono t) : 59453308800 ≤ second t ∧ second t < 68043243392 := by
  unfold second; rw [if_pos m]; omega

theorem total_eq (t : TIME) : total t = second t * 1000000000 + nanosecond t := rfl

theorem wall_facts (n : Int) : nanosecond (wall n) = n % 1000000000 ∧ ¬ mono (wall n) ∧ (wall n).«f_wall».toNat < 2^30 := by
  have k : (wall n).«f_wall».toNat = (n % 1000000000).toNat := by
    unfold wall; rw [BitVec.toNat_ofNat]; omega
  refine ⟨by unfold nanosecond; rw [k]; omega, by unfold mono; rw [k]; omega, by rw [k]; omega⟩

theorem wall_ext (n : Int) : (wall n).«f_ext» = n / 1000000000 := rfl

theorem total_wall (n : Int) : total (wall n) = n := by
  have ⟨a, b, _⟩ := wall_facts n
  have : second (wall n) = n / 1000000000 := by unfold second; rw [if_neg b, wall_ext]
  rw [total_eq, a, this]; omega

theorem mono_wall (n : Int) : ¬ mono (wall n) := (wall_facts n).2.1

theorem valid_wall {n : Int} (h : -9223372036854775808000000000 ≤ n ∧ n < 9223372036854775808000000000) : Valid (wall n) := by
  have ⟨a, b, c⟩ := wall_facts n
  exact ⟨by rw [a]; omega, .inr c, by unfold InRange; rw [wall_ext]; omega⟩

theorem reading_wall {n : Int} (x : Int) (h : 59453308800000000000 ≤ n ∧ n < 68043243392000000000) :
    (reading n x).«f_wall».toNat = 2^63 + (n / 1000000000 - 59453308800).toNat * 2^30 + (n % 1000000000).toNat := by
  unfold reading; rw [BitVec.toNat_ofNat]; omega

theorem reading_ext (n x : Int) : (reading n x).«f_ext» = x := rfl

theorem mono_reading {n : Int} (x : Int) (h : 59453308800000000000 ≤ n ∧ n < 68043243392000000000) : mono (reading n x) := by
  unfold mono; rw [reading_wall x h]; omega

theorem nano_reading {n : Int} (x : Int) (h : 59453308800000000000 ≤ n ∧ n < 68043243392000000000) :
    nanosecond (reading n x) = n % 1000000000 := by unfold nanosecond; rw [reading_wall x h]; omega

theorem total_reading {n : Int} (x : Int) (h : 59453308800000000000 ≤ n ∧ n < 68043243392000000000) : total (reading n x) = n := by
  have s : second (reading n x) = 59453308800 + (((reading n x).«f_wall».toNat / 2^30 % 2^33 : Nat) : Int) := by
    unfold second; rw [if_pos (mono_reading x h)]
  rw [total_eq, nano_reading x h, s, reading_wall x h]; omega

theorem valid_reading {n x : Int} (h : 59453308800000000000 ≤ n ∧ n < 68043243392000000000) (hx : InRange x) : Valid (reading n x) :=
  ⟨by rw [nano_reading x h]; omega, .inl (mono_reading x h), hx⟩

theorem total_range {t : TIME} (h : Valid t) : -9223372036854775808000000000 ≤ total t ∧ total t < 9223372036854775808000000000 := by
  have a := h.1
  have b : 0 ≤ nanosecond t := by unfold nanosecond; omega
  have c := h.2.2
  unfold InRange at c
  have d : -9223372036854775808 ≤ second t ∧ second t ≤ 9223372036854775807 := by unfold second; split <;> omega
  rw [total_eq]; omega

theorem total_mono {t : TIME} (h : Valid t) (m : mono t) : 59453308800000000000 ≤ total t ∧ total t < 68043243392000000000 := by
  have a := h.1
  have b : 0 ≤ nanosecond t := by unfold nanosecond; omega
  have c := mono_sec m
  rw [total_eq]; omega

theorem add_reading {t : TIME} {d : Int} (h : Valid t) (hd : InRange d) (m : mono t) (a : 59453308800000000000 ≤ total t + d)
    (b : total t + d < 68043243392000000000) (c : InRange (t.«f_ext» + d)) : add t d = zoned (reading (total t + d) (t.«f_ext» + d)) t.«f_loc» := by
  unfold add; rw [hide_eq, if_pos ⟨h, hd⟩, if_pos ⟨m, a, b, c⟩]

theorem add_wall {t : TIME} {d : Int} (h : Valid t) (hd : InRange d)
    (m : ¬ (mono t ∧ 59453308800000000000 ≤ total t + d ∧ total t + d < 68043243392000000000 ∧ InRange (t.«f_ext» + d))) :
    add t d = zoned (if total t + d < -9223372036854775808000000000 then wall (-9223372036854775807000000000 + (total t + d) % 1000000000)
      else if 9223372036854775808000000000 ≤ total t + d then wall (9223372036854775807000000000 + (total t + d) % 1000000000)
      else wall (total t + d)) t.«f_loc» := by
  unfold add; rw [hide_eq, if_pos ⟨h, hd⟩, if_neg m]

/-- The time that Add gives, as far as a rule can tell. -/
theorem add_spec (t : TIME) (d : Int) (h : Valid t) (hd : InRange d) :
    Valid (add t d) ∧
    (mono t ∧ 59453308800000000000 ≤ total t + d ∧ total t + d < 68043243392000000000 ∧ InRange (t.«f_ext» + d) ∧
      mono (add t d) ∧ (add t d).«f_ext» = t.«f_ext» + d ∧ total (add t d) = total t + d ∨
     ¬ (mono t ∧ 59453308800000000000 ≤ total t + d ∧ total t + d < 68043243392000000000 ∧ InRange (t.«f_ext» + d)) ∧
      ¬ mono (add t d) ∧
      (total t + d < -9223372036854775808000000000 ∧ total (add t d) = -9223372036854775807000000000 + (total t + d) % 1000000000 ∨
       9223372036854775808000000000 ≤ total t + d ∧ total (add t d) = 9223372036854775807000000000 + (total t + d) % 1000000000 ∨
       -9223372036854775808000000000 ≤ total t + d ∧ total t + d < 9223372036854775808000000000 ∧ total (add t d) = total t + d)) := by
  by_cases c : mono t ∧ 59453308800000000000 ≤ total t + d ∧ total t + d < 68043243392000000000 ∧ InRange (t.«f_ext» + d)
  · rw [add_reading h hd c.1 c.2.1 c.2.2.1 c.2.2.2]
    have r := And.intro c.2.1 c.2.2.1
    exact ⟨valid_reading r c.2.2.2, .inl ⟨c.1, c.2.1, c.2.2.1, c.2.2.2, mono_reading (t.«f_ext» + d) r, reading_ext (total t + d) _, total_reading (t.«f_ext» + d) r⟩⟩
  · rw [add_wall h hd c]
    split
    · exact ⟨valid_wall (by omega), .inr ⟨c, mono_wall _, .inl ⟨by assumption, total_wall _⟩⟩⟩
    · split
      · exact ⟨valid_wall (by omega), .inr ⟨c, mono_wall _, .inr (.inl ⟨by assumption, total_wall _⟩)⟩⟩
      · exact ⟨valid_wall (by omega), .inr ⟨c, mono_wall _, .inr (.inr ⟨by omega, by omega, total_wall _⟩)⟩⟩

/-! What a proof uses about each function. It knows for every time whether it is
valid and whether it has a monotonic reading. The two cases of a call have a lemma
each. Otherwise it only looks at the numbers `total t` and `t.f_ext`. -/

theorem ext_range {t : TIME} (h : Valid t) : -9223372036854775808 ≤ t.«f_ext» ∧ t.«f_ext» ≤ 9223372036854775807 := h.2.2

theorem add_mono {t : TIME} {d : Int} (h : Valid t) (m : mono t) (hd : InRange d) :
    (59453308800000000000 ≤ total t + d ∧ total t + d < 68043243392000000000 ∧ -9223372036854775808 ≤ t.«f_ext» + d ∧
      t.«f_ext» + d ≤ 9223372036854775807 ∧ Valid (add t d) ∧ mono (add t d) ∧
      (add t d).«f_ext» = t.«f_ext» + d ∧ total (add t d) = total t + d) ∨
    ((total t + d < 59453308800000000000 ∨ 68043243392000000000 ≤ total t + d ∨ t.«f_ext» + d < -9223372036854775808 ∨
      9223372036854775807 < t.«f_ext» + d) ∧ Valid (add t d) ∧ ¬ mono (add t d) ∧ total (add t d) = total t + d) := by
  have r := total_mono h m
  have ⟨v, s⟩ := add_spec t d h hd
  unfold InRange at hd s
  rcases s with ⟨_, a, b, c, m', e, s⟩ | ⟨n, m', s⟩
  · exact .inl ⟨a, b, c.1, c.2, v, m', e, s⟩
  · refine .inr ⟨?_, v, m', ?_⟩
    · refine Decidable.byContradiction fun k => n ⟨m, ?_, ?_, ?_, ?_⟩ <;> omega
    · omega

theorem add_plain {t : TIME} {d : Int} (h : Valid t) (m : ¬ mono t) (hd : InRange d) :
    (total t + d < -9223372036854775808000000000 ∧ Valid (add t d) ∧ ¬ mono (add t d) ∧
      total (add t d) = -9223372036854775807000000000 + (total t + d) % 1000000000) ∨
    (9223372036854775808000000000 ≤ total t + d ∧ Valid (add t d) ∧ ¬ mono (add t d) ∧
      total (add t d) = 9223372036854775807000000000 + (total t + d) % 1000000000) ∨
    (-9223372036854775808000000000 ≤ total t + d ∧ total t + d < 9223372036854775808000000000 ∧ Valid (add t d) ∧
      ¬ mono (add t d) ∧ total (add t d) = total t + d) := by
  have ⟨v, s⟩ := add_spec t d h hd
  rcases s with ⟨n, _⟩ | ⟨_, m', s⟩
  · exact absurd n m
  · rcases s with ⟨a, s⟩ | ⟨a, s⟩ | ⟨a, b, s⟩
    · exact .inl ⟨a, v, m', s⟩
    · exact .inr (.inl ⟨a, v, m', s⟩)
    · exact .inr (.inr ⟨a, b, v, m', s⟩)

/-! These hold by definition: the location is no part of the moment. -/
theorem zoned_loc (t : TIME) (l : BitVec 64) : (zoned t l).«f_loc» = l := rfl
theorem moved_loc (t : TIME) (l : BitVec 64) : (moved t l).«f_loc» = l := rfl
theorem utc_loc (t : TIME) : (utc t).«f_loc» = 0 := rfl
theorem loc_loc (t : TIME) : (loc t).«f_loc» = 2 := rfl
theorem add_loc (t : TIME) (d : Int) : (add t d).«f_loc» = t.«f_loc» := rfl
theorem fromUnix_loc (s n : Int) : (fromUnix s n).«f_loc» = 2 := rfl
theorem fromMilli_loc (m : Int) : (fromMilli m).«f_loc» = 2 := rfl

theorem moved_facts {t : TIME} (l : BitVec 64) (h : Valid t) : Valid (moved t l) ∧ ¬ mono (moved t l) ∧ total (moved t l) = total t := by
  unfold moved; rw [hide_eq, if_pos h]; exact ⟨valid_wall (total_range h), mono_wall _, total_wall _⟩

theorem utc_facts {t : TIME} (h : Valid t) : Valid (utc t) ∧ ¬ mono (utc t) ∧ total (utc t) = total t := moved_facts 0 h
theorem loc_facts {t : TIME} (h : Valid t) : Valid (loc t) ∧ ¬ mono (loc t) ∧ total (loc t) = total t := moved_facts 2 h

theorem nano_total {t : TIME} (h : Valid t) : nano t = total t % 1000000000 := by
  have a := h.1
  have b : 0 ≤ nanosecond t := by unfold nanosecond; omega
  unfold nano; rw [hide_eq, total_eq]; omega

theorem wrap64_range (n : Int) : InRange (wrap64 n) := by
  have a := BitVec.le_toInt (BitVec.ofInt 64 n)
  have b := BitVec.toInt_lt (x := BitVec.ofInt 64 n)
  unfold InRange wrap64; omega

theorem toInt_range (x : BitVec 64) : InRange x.toInt := by
  have a := BitVec.le_toInt x
  have b := BitVec.toInt_lt (x := x)
  unfold InRange; omega

theorem fromUnix_facts {s n : Int} (hs : InRange s) (hn : InRange n) :
    Valid (fromUnix s n) ∧ ¬ mono (fromUnix s n) ∧
    total (fromUnix s n) = (BitVec.ofInt 64 (s + n / 1000000000 + 62135596800)).toInt * 1000000000 + n % 1000000000 := by
  have r := wrap64_range (s + n / 1000000000 + 62135596800)
  unfold InRange at r
  unfold fromUnix; rw [hide_eq, if_pos ⟨hs, hn⟩]
  exact ⟨valid_wall (by omega), mono_wall _, total_wall _⟩

theorem fromMilli_facts {m : Int} (h : InRange m) :
    Valid (fromMilli m) ∧ ¬ mono (fromMilli m) ∧ total (fromMilli m) = m * 1000000 + 62135596800000000000 := by
  have r := h
  unfold InRange at r
  unfold fromMilli; rw [hide_eq, if_pos h]
  exact ⟨valid_wall (by omega), mono_wall _, total_wall _⟩

theorem gap_mono {t u : TIME} (m : mono t) (n : mono u) : gap t u = t.«f_ext» - u.«f_ext» := if_pos ⟨m, n⟩

theorem gap_wall {t u : TIME} (m : ¬ (mono t ∧ mono u)) : gap t u = total t - total u := if_neg m

section
variable {t u : TIME} (h : Valid t) (k : Valid u)
include h k

theorem sub_gap : sub t u = if gap t u < -9223372036854775808 then -9223372036854775808
    else if 9223372036854775807 < gap t u then 9223372036854775807 else gap t u := by
  unfold sub; rw [hide_eq]; exact if_pos ⟨h, k⟩

theorem compare_gap : Vergo.Time.compare t u = if gap t u < 0 then -1 else if 0 < gap t u then 1 else 0 := by
  have a := h.1; have b := k.1
  have c : 0 ≤ nanosecond t := by unfold nanosecond; omega
  have d : 0 ≤ nanosecond u := by unfold nanosecond; omega
  unfold Vergo.Time.compare gap order; simp only [hide_eq, total_eq]
  repeat' split
  all_goals omega

theorem before_gap : before t u = decide (gap t u < 0) := by
  unfold before; rw [compare_gap h k]; exact decide_eq_decide.mpr (by repeat' split <;> omega)

theorem after_gap : after t u = decide (0 < gap t u) := by
  unfold after; rw [compare_gap h k]; exact decide_eq_decide.mpr (by repeat' split <;> omega)

theorem equal_gap : equal t u = decide (gap t u = 0) := by
  unfold equal; rw [compare_gap h k]; exact decide_eq_decide.mpr (by repeat' split <;> omega)

end

theorem isZero_total {t : TIME} (h : Valid t) : isZero t = decide (total t = 0) := by
  unfold isZero; rw [hide_eq]; exact if_pos h

theorem unix_total {t : TIME} (h : Valid t) : unix t = (BitVec.ofInt 64 (total t / 1000000000 - 62135596800)).toInt := by
  unfold unix; rw [hide_eq]; exact if_pos h

theorem unixMilli_total {t : TIME} (h : Valid t) : unixMilli t = (BitVec.ofInt 64 (total t / 1000000 - 62135596800000)).toInt := by
  unfold unixMilli; rw [hide_eq]; exact if_pos h

theorem unixMicro_total {t : TIME} (h : Valid t) : unixMicro t = (BitVec.ofInt 64 (total t / 1000 - 62135596800000000)).toInt := by
  unfold unixMicro; rw [hide_eq]; exact if_pos h

theorem unixNano_total {t : TIME} (h : Valid t) : unixNano t = (BitVec.ofInt 64 (total t - 62135596800000000000)).toInt := by
  unfold unixNano; rw [hide_eq]; exact if_pos h

theorem answer_facts (key : List (BitVec 8)) (part : Nat) :
    Valid (TIME.mk (answer key part).«f_wall» (answer key part).«f_ext» (answer key part).«f_loc») := (rawAnswer key part).property

end RuleTimes
