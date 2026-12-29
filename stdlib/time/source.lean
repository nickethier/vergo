/- Go's source for the functions of package time, as Vergo models it, computes what
   internal/core/Times.lean says. TestTimeSource puts the models of the current Go
   release in front of this file, each in a namespace of its own under Source, and
   then the facts in time_facts.lean. -/
set_option linter.unusedSimpArgs false

open Vergo.Time RuleTimes

namespace Source.Sub
abbrev T := TIME

theorem flag (w : BitVec 64) : (w &&& 9223372036854775808 ≠ 0) ↔ 2^63 ≤ w.toNat := by
  have : (w &&& 9223372036854775808#64) = if w.msb then 9223372036854775808#64 else 0 := by
    ext i hi
    by_cases h : i = 63
    · subst h; simp [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_eq_getElem]; split <;> simp_all
    · have : (9223372036854775808#64).getLsbD i = false := by
        rw [show (9223372036854775808#64) = BitVec.twoPow 64 63 from rfl]; simp [BitVec.getLsbD_twoPow]; omega
      simp [BitVec.getElem_and, ← BitVec.getLsbD_eq_getElem, this]; split <;> simp_all
  rw [show (9223372036854775808 : BitVec 64) = 9223372036854775808#64 from rfl, this, BitVec.msb_eq_decide]
  by_cases h : 2^63 ≤ w.toNat <;> simp [h]

theorem low (w : BitVec 64) : (w &&& 1073741823).toNat = w.toNat % 2^30 := by
  have := Nat.and_two_pow_sub_one_eq_mod w.toNat 30
  simpa using this

theorem raw_nsec (t : T) : Callee2.implementation t = nanosecond t := by
  unfold Callee2.implementation nanosecond
  rw [low, BitVec.toInt_eq_toNat_cond]; simp; omega

theorem field (w : BitVec 64) : ((w <<< 1) >>> 31).toNat = w.toNat / 2^30 % 2^33 := by
  simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega

theorem raw_sec (t : T) : Callee1.implementation t = second t := by
  unfold Callee1.implementation second mono
  simp only [flag, show (1:Nat) < 64 from by decide, if_true, field]
  split
  · simp only [BitVec.toInt_ofNat', BitVec.toInt_ofInt, Int.bmod_def]; omega
  · rfl

theorem join (a b k : Nat) (h : b < 2^k) (d : a % 2^k = 0) : a ||| b = a + b := by
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero d
  exact (Nat.two_pow_add_eq_or_of_lt h q).symm

theorem parts (w m : BitVec 64) : w = (w &&& ~~~m) + (w &&& m) := by
  rw [BitVec.add_eq_or_of_and_eq_zero]
  · ext i hi; simp; cases w[i] <;> cases m[i] <;> simp
  · ext i hi; simp; cases w[i] <;> cases m[i] <;> simp

theorem setn (w : BitVec 64) (n : Int) (h : 0 ≤ n) (l : n < 2^30) :
    ((w &&& ~~~1073741823) ||| BitVec.ofInt 64 n).toNat = w.toNat - w.toNat % 2^30 + n.toNat := by
  have e : (w &&& ~~~1073741823).toNat = w.toNat - w.toNat % 2^30 := by
    have h1 : w = (w &&& ~~~1073741823) + (w &&& 1073741823) := by
      exact parts w _
    have h2 := congrArg BitVec.toNat h1
    have h3 := low w
    have h4 : (w &&& ~~~1073741823).toNat ≤ w.toNat := by
      rw [BitVec.toNat_and]; exact Nat.and_le_left
    rw [BitVec.toNat_add, h3] at h2
    have := w.isLt
    omega
  have o : (BitVec.ofInt 64 n).toNat = n.toNat := by rw [BitVec.toNat_ofInt]; omega
  rw [BitVec.toNat_or, e, o, join _ _ 30 (by omega) (by omega)]

theorem pack (w : BitVec 64) (d : Int) (h : 0 ≤ d) (l : d < 2^33) :
    (((w &&& (1073741823 : BitVec 64)) ||| ((BitVec.ofInt 64 d) <<< 30)) ||| 9223372036854775808).toNat
      = 2^63 + d.toNat * 2^30 + w.toNat % 2^30 := by
  have o : (BitVec.ofInt 64 d).toNat = d.toNat := by rw [BitVec.toNat_ofInt]; omega
  have s : ((BitVec.ofInt 64 d) <<< 30).toNat = d.toNat * 2^30 := by
    rw [BitVec.toNat_shiftLeft, o, Nat.shiftLeft_eq]; omega
  have i : w.toNat % 2^30 ||| d.toNat * 2^30 = d.toNat * 2^30 + w.toNat % 2^30 := by
    rw [Nat.or_comm]; exact join _ _ 30 (by omega) (by omega)
  have j : (d.toNat * 2^30 + w.toNat % 2^30) ||| 2^63 = 2^63 + (d.toNat * 2^30 + w.toNat % 2^30) := by
    rw [Nat.or_comm]; exact join _ _ 63 (by omega) (by omega)
  rw [BitVec.toNat_or, BitVec.toNat_or, low, s, i,
    show (9223372036854775808 : BitVec 64).toNat = 2^63 from rfl, j]
  omega

theorem raw_strip (t : T) (h : Valid t) : Callee3.Callee2.implementation t = zoned (wall (total t)) t.«f_loc» := by
  have s := raw_sec t; unfold Callee1.implementation at s
  unfold Callee3.Callee2.implementation Callee3.Callee2.Callee0.implementation wall
  rw [s]; simp only [flag]
  obtain ⟨a, b, c⟩ := h
  have r : total t / 1000000000 = second t ∧ total t % 1000000000 = nanosecond t := by
    have : 0 ≤ nanosecond t := by unfold nanosecond; omega
    unfold total; omega
  rw [r.1, r.2]
  split
  · congr 1; apply BitVec.eq_of_toNat_eq; rw [low]; simp [nanosecond]; omega
  · rename_i m
    have w : t.«f_wall».toNat < 2^30 := by unfold mono at b; omega
    have e : second t = t.«f_ext» := by unfold second mono; rw [if_neg m]
    rw [e]
    cases t with | mk x y =>
    simp only [zoned, TIME.mk.injEq, and_true]
    apply BitVec.eq_of_toNat_eq; simp [nanosecond] at *; omega
/-- What addSec does to a valid second. -/

theorem raw_addSec_wall (w : BitVec 64) (x d : Int) (l : BitVec 64) (hw : w.toNat < 2^30) (hx : InRange x) (hd : -9300000000 ≤ d ∧ d ≤ 9300000000) :
    Callee3.Callee1.implementation ⟨w, x, l⟩ d = ⟨w, if x + d < -9223372036854775808 then -9223372036854775807 else if 9223372036854775807 < x + d then 9223372036854775807 else x + d, l⟩ := by
  have m : ¬ (w &&& 9223372036854775808 ≠ 0) := by rw [flag]; omega
  unfold InRange at hx
  unfold Callee3.Callee1.implementation
  simp only [m, if_false]
  have e : (BitVec.ofInt 64 (x + d)).toInt = if x + d < -9223372036854775808 then x + d + 2^64 else if 9223372036854775807 < x + d then x + d - 2^64 else x + d := by
    rw [BitVec.toInt_ofInt, Int.bmod_def]; split <;> split <;> (try split) <;> omega
  rw [e]
  repeat' split
  all_goals simp_all
  all_goals omega

theorem raw_addSec_mono (t : T) (d : Int) (h : Valid t) (m : mono t) (hd : -9300000000 ≤ d ∧ d ≤ 9300000000) :
    Callee3.Callee1.implementation t d =
      if 0 ≤ second t - 59453308800 + d ∧ second t - 59453308800 + d < 2^33 then
        ⟨BitVec.ofNat 64 (2^63 + (second t - 59453308800 + d).toNat * 2^30 + t.«f_wall».toNat % 2^30), t.«f_ext», t.«f_loc»⟩
      else ⟨BitVec.ofNat 64 (nanosecond t).toNat, second t + d, t.«f_loc»⟩ := by
  have s := raw_strip t h
  unfold Callee3.Callee2.implementation Callee3.Callee2.Callee0.implementation at s
  have f : (t.«f_wall» &&& 9223372036854775808 ≠ 0) := (flag _).mpr m
  have q : second t = 59453308800 + ((t.«f_wall».toNat / 2^30 % 2^33 : Nat) : Int) := by unfold second; rw [if_pos m]
  have r : total t / 1000000000 = second t ∧ total t % 1000000000 = nanosecond t := by
    have := h.1
    have : 0 ≤ nanosecond t := by unfold nanosecond; omega
    unfold total; omega
  unfold Callee3.Callee1.implementation Callee3.Callee1.Callee0.implementation Callee3.Callee1.Callee0.Callee0.implementation
  rw [s]
  simp only [f, if_true, ne_eq, not_false_eq_true, show (1:Nat) < 64 from by decide, show (30:Nat) < 64 from by decide, field, wall, zoned, r.1, r.2]
  have a : (BitVec.ofNat 64 (t.«f_wall».toNat / 2^30 % 2^33)).toInt = second t - 59453308800 := by
    rw [q, BitVec.toInt_ofNat', Int.bmod_def]; omega
  have b : (BitVec.ofInt 64 (second t - 59453308800 + d)).toInt = second t - 59453308800 + d := by
    rw [BitVec.toInt_ofInt, Int.bmod_def]; omega
  have c : (BitVec.ofInt 64 (second t + d)).toInt = second t + d := by
    rw [BitVec.toInt_ofInt, Int.bmod_def]; omega
  rw [a, b, c]
  by_cases p : 0 ≤ second t - 59453308800 + d
  · by_cases p' : second t - 59453308800 + d < 2^33
    · rw [if_pos p, if_pos (by omega), if_pos ⟨p, p'⟩]
      congr 1; apply BitVec.eq_of_toNat_eq; rw [pack _ _ p p', BitVec.toNat_ofNat]; omega
    · have np := fun (h : 0 ≤ second t - 59453308800 + d ∧ second t - 59453308800 + d < 2^33) => p' h.2
      repeat' split
      all_goals first | with_reducible rfl | (exfalso; omega) | (exfalso; simp_all; done) | (exfalso; simp_all; omega) | (exfalso; omega)
  · have np := fun (h : 0 ≤ second t - 59453308800 + d ∧ second t - 59453308800 + d < 2^33) => p h.1
    repeat' split
    all_goals first | with_reducible rfl | (exfalso; omega) | (exfalso; simp_all; done) | (exfalso; simp_all; omega) | (exfalso; omega)
def fin (r : T) (d : Int) : T :=
  let e := (BitVec.ofInt 64 (r.«f_ext» + d)).toInt
  let k := TIME.mk r.«f_wall» e r.«f_loc»
  if (r.«f_wall» &&& 9223372036854775808) ≠ 0 then
    (if d < 0 then (if e > r.«f_ext» then Callee3.Callee2.implementation r else if d > 0 then (if e < r.«f_ext» then Callee3.Callee2.implementation r else k) else k)
     else if d > 0 then (if e < r.«f_ext» then Callee3.Callee2.implementation r else k) else k)
  else r
def part (t : T) (n : Int) : T := ⟨(t.«f_wall» &&& (~~~1073741823)) ||| BitVec.ofInt 64 n, t.«f_ext», t.«f_loc»⟩

theorem shape (t : T) (d : Int) : Callee3.implementation t d =
    let n := (BitVec.ofInt 32 ((Callee3.Callee0.implementation t) + (BitVec.ofInt 32 (BitVec.ofInt 64 (Int.tmod d (1000000000 : Int))).toInt).toInt)).toInt
    let q := (BitVec.ofInt 64 (Int.tdiv d (1000000000 : Int))).toInt
    if n ≥ 1000000000 then fin (Callee3.Callee1.implementation (part t (BitVec.ofInt 32 (n - 1000000000)).toInt) (BitVec.ofInt 64 (1 + q)).toInt) d
    else if n < 0 then fin (Callee3.Callee1.implementation (part t (BitVec.ofInt 32 (1000000000 + n)).toInt) (BitVec.ofInt 64 (q - 1)).toInt) d
    else fin (Callee3.Callee1.implementation (part t n) q) d := by
  rfl

theorem part_ext (t : T) (n : Int) : (part t n).«f_ext» = t.«f_ext» := rfl

theorem part_loc (t : T) (n : Int) : (part t n).«f_loc» = t.«f_loc» := rfl

theorem part_mk (t : T) (n : Int) : part t n = ⟨(part t n).«f_wall», t.«f_ext», t.«f_loc»⟩ := rfl

theorem part_facts (t : T) (n : Int) (h : Valid t) (a : 0 ≤ n) (b : n < 1000000000) :
    Valid (part t n) ∧ second (part t n) = second t ∧ nanosecond (part t n) = n ∧ (mono (part t n) ↔ mono t) ∧
    ((part t n).«f_wall».toNat % 2^30 = n.toNat) ∧ (¬ mono t → (part t n).«f_wall» = BitVec.ofNat 64 n.toNat) := by
  have s := setn t.«f_wall» n a (by omega)
  have w := t.«f_wall».isLt
  obtain ⟨h1, h2, h3⟩ := h
  have k : (part t n).«f_wall».toNat = t.«f_wall».toNat - t.«f_wall».toNat % 2^30 + n.toNat := s
  have m : mono (part t n) ↔ mono t := by unfold mono; rw [k]; omega
  have x : nanosecond (part t n) = n := by unfold nanosecond; rw [k]; omega
  refine ⟨⟨by omega, ?_, h3⟩, ?_, x, m, by omega, ?_⟩
  · rw [m]; rcases h2 with h2 | h2
    · exact .inl h2
    · right; rw [k]; omega
  · unfold second; simp only [m, k]
    split
    · omega
    · rfl
  · intro nm; apply BitVec.eq_of_toNat_eq; rw [k, BitVec.toNat_ofNat]
    have := h2.resolve_left nm; omega

theorem wrap_id {x : Int} (h : InRange x) : (BitVec.ofInt 64 x).toInt = x := by
  unfold InRange at h; rw [BitVec.toInt_ofInt, Int.bmod_def]; omega

theorem fin_mono (z : T) (d : Int) (v : Valid z) (m : mono z) (hd : InRange d) :
    fin z d = if InRange (z.«f_ext» + d) then ⟨z.«f_wall», z.«f_ext» + d, z.«f_loc»⟩ else zoned (wall (total z)) z.«f_loc» := by
  have fl : (z.«f_wall» &&& 9223372036854775808) ≠ 0 := (flag _).mpr m
  have x := v.2.2
  have sr := raw_strip z v
  generalize zoned (wall (total z)) z.«f_loc» = other at *
  unfold fin
  rw [sr, if_pos fl]
  generalize z.«f_ext» = c at *
  by_cases ov : InRange (c + d)
  · rw [if_pos ov, wrap_id ov]
    repeat' split
    all_goals first | with_reducible rfl | (exfalso; omega)
  · rw [if_neg ov]
    unfold InRange at *
    have ee : (BitVec.ofInt 64 (c + d)).toInt = c + d + 2^64 ∧ c + d < 0 ∨ (BitVec.ofInt 64 (c + d)).toInt = c + d - 2^64 ∧ 0 < c + d := by
      rw [BitVec.toInt_ofInt, Int.bmod_def]; split <;> omega
    generalize (BitVec.ofInt 64 (c + d)).toInt = e at *
    repeat' split
    all_goals first | with_reducible rfl | (exfalso; omega)

theorem fin_plain (z : T) (d : Int) (m : ¬ mono z) : fin z d = z := by
  have fl : ¬ (z.«f_wall» &&& 9223372036854775808) ≠ 0 := fun h => m ((flag _).mp h)
  unfold fin; exact if_neg fl

theorem fin_add (t : T) (d n q : Int) (h : Valid t) (hd : InRange d) (a : 0 ≤ n) (b : n < 1000000000)
    (e : q * 1000000000 + n = nanosecond t + d) :
    fin (Callee3.Callee1.implementation (part t n) q) d = add t d := by
  obtain ⟨v, s, ns, m, w, w'⟩ := part_facts t n h a b
  have ho := h.1
  have hz : 0 ≤ nanosecond t := by unfold nanosecond; omega
  have hq : -9300000000 ≤ q ∧ q ≤ 9300000000 := by unfold InRange at hd; omega
  have tot : total t + d = (second t + q) * 1000000000 + n := by unfold total; omega
  have dv : (total t + d) / 1000000000 = second t + q ∧ (total t + d) % 1000000000 = n := by omega
  by_cases mt : mono t
  · have ms := mono_sec mt
    rw [raw_addSec_mono _ _ v (m.mpr mt) hq, s, ns, w]
    by_cases r : 0 ≤ second t - 59453308800 + q ∧ second t - 59453308800 + q < 2^33
    · rw [if_pos r]
      have zw : (BitVec.ofNat 64 (2^63 + (second t - 59453308800 + q).toNat * 2^30 + n.toNat)).toNat = 2^63 + (second t - 59453308800 + q).toNat * 2^30 + n.toNat := by
        rw [BitVec.toNat_ofNat]; omega
      have rd : ∀ x, zoned (reading (total t + d) x) t.«f_loc» = ⟨BitVec.ofNat 64 (2^63 + (second t - 59453308800 + q).toNat * 2^30 + n.toNat), x, t.«f_loc»⟩ := by
        intro x; unfold reading zoned; rw [dv.1, dv.2, show second t + q - 59453308800 = second t - 59453308800 + q by omega]
      have pe := part_ext t n
      rw [pe, part_loc, ← rd]
      have zw : (zoned (reading (total t + d) t.«f_ext») t.«f_loc»).«f_wall».toNat = 2^63 + (second t - 59453308800 + q).toNat * 2^30 + n.toNat := by rw [rd]; exact zw
      have zx : (zoned (reading (total t + d) t.«f_ext») t.«f_loc»).«f_ext» = t.«f_ext» := by rw [rd]
      have rw' : ∀ x, zoned (reading (total t + d) x) t.«f_loc» = ⟨(zoned (reading (total t + d) t.«f_ext») t.«f_loc»).«f_wall», x, t.«f_loc»⟩ := by intro x; rw [rd, rd]
      have zl : (zoned (reading (total t + d) t.«f_ext») t.«f_loc»).«f_loc» = t.«f_loc» := zoned_loc _ _
      generalize zoned (reading (total t + d) t.«f_ext») t.«f_loc» = z at *
      have zm : mono z := by unfold mono; rw [zw]; omega
      have zn : nanosecond z = n := by unfold nanosecond; rw [zw]; omega
      have zs : second z = second t + q := by
        have : second z = 59453308800 + ((z.«f_wall».toNat / 2^30 % 2^33 : Nat) : Int) := by unfold second; rw [if_pos zm]
        rw [this, zw]; omega
      have zv : Valid z := ⟨by omega, .inl zm, by rw [zx]; exact h.2.2⟩
      have zt : total z = total t + d := by rw [total_eq, zn, zs, tot]
      rw [fin_mono z d zv zm hd, zx, zt, zl]
      by_cases ov : InRange (t.«f_ext» + d)
      · rw [if_pos ov, add_reading h hd mt (by omega) (by omega) ov, rw']
      · have R := add_wall h hd (fun h => ov h.2.2.2)
        rw [if_neg (by omega), if_neg (by omega)] at R
        rw [if_neg ov, R]
    · rw [if_neg r]
      have R := add_wall h hd (fun h => r (by omega))
      rw [if_neg (by omega), if_neg (by omega)] at R
      rw [R, fin_plain _ _ (by unfold mono; rw [BitVec.toNat_ofNat]; omega)]
      unfold wall zoned; rw [dv.1, dv.2, part_loc]
  · have pw : part t n = ⟨BitVec.ofNat 64 n.toNat, t.«f_ext», t.«f_loc»⟩ := by
      rw [part_mk, w' mt]
    have se : second t = t.«f_ext» := by unfold second; rw [if_neg mt]
    have nn : (BitVec.ofNat 64 n.toNat).toNat = n.toNat := by rw [BitVec.toNat_ofNat]; omega
    have x3 := h.2.2
    unfold InRange at x3
    rw [pw, raw_addSec_wall _ _ _ _ (by rw [nn]; omega) h.2.2 hq, fin_plain _ _ (by unfold mono; rw [nn]; omega)]
    have wl : ∀ s : Int, zoned (wall (s * 1000000000 + n)) t.«f_loc» = ⟨BitVec.ofNat 64 n.toNat, s, t.«f_loc»⟩ := by
      intro s; unfold wall zoned; rw [show (s * 1000000000 + n) % 1000000000 = n by omega, show (s * 1000000000 + n) / 1000000000 = s by omega]
    rw [add_wall h hd (fun h => mt h.1), dv.2, tot, se]
    by_cases c1 : t.«f_ext» + q < -9223372036854775808
    · rw [if_pos c1, if_pos (by omega)]; exact (wl (-9223372036854775807)).symm
    · rw [if_neg c1]
      by_cases c2 : 9223372036854775807 < t.«f_ext» + q
      · rw [if_pos c2, if_neg (by omega), if_pos (by omega)]; exact (wl 9223372036854775807).symm
      · rw [if_neg c2, if_neg (by omega), if_neg (by omega)]; exact (wl _).symm

theorem raw_add (t : T) (d : Int) (h : Valid t) (hd : InRange d) : Callee3.implementation t d = add t d := by
  rw [shape]
  have rn : Callee3.Callee0.implementation t = nanosecond t := raw_nsec t
  have ho := h.1
  have hz : 0 ≤ nanosecond t := by unfold nanosecond; omega
  have tm : Int.tmod d 1000000000 = d - 1000000000 * Int.tdiv d 1000000000 := by
    have := Int.tmod_add_tdiv d 1000000000; omega
  have rr : -1000000000 < Int.tmod d 1000000000 ∧ Int.tmod d 1000000000 < 1000000000 :=
    ⟨by have := Int.lt_tmod_of_pos d (show (0:Int) < 1000000000 by decide); omega, Int.tmod_lt_of_pos d (by decide)⟩
  have hd' := hd
  unfold InRange at hd'
  have w32 : ∀ x : Int, -2147483648 ≤ x → x ≤ 2147483647 → (BitVec.ofInt 32 x).toInt = x := by
    intro x _ _; rw [BitVec.toInt_ofInt, Int.bmod_def]; omega
  have m32 : (BitVec.ofInt 32 (BitVec.ofInt 64 (Int.tmod d 1000000000)).toInt).toInt = Int.tmod d 1000000000 := by
    rw [wrap_id (by unfold InRange; omega), w32 _ (by omega) (by omega)]
  have q64 : (BitVec.ofInt 64 (Int.tdiv d 1000000000)).toInt = Int.tdiv d 1000000000 := wrap_id (by unfold InRange; omega)
  simp only [rn, m32, q64]
  rw [w32 (nanosecond t + Int.tmod d 1000000000) (by omega) (by omega)]
  split
  · rw [w32 _ (by omega) (by omega), wrap_id (by unfold InRange; omega)]
    exact fin_add t d _ _ h hd (by omega) (by omega) (by omega)
  · split
    · rw [w32 _ (by omega) (by omega), wrap_id (by unfold InRange; omega)]
      exact fin_add t d _ _ h hd (by omega) (by omega) (by omega)
    · exact fin_add t d _ _ h hd (by omega) (by omega) (by omega)

theorem both (t u : T) : (((t.«f_wall» &&& u.«f_wall») &&& 9223372036854775808) ≠ 0) ↔ (mono t ∧ mono u) := by
  rw [flag, BitVec.toNat_and]
  have a := flag t.«f_wall»; have b := flag u.«f_wall»
  have x := t.«f_wall».isLt; have y := u.«f_wall».isLt
  unfold mono
  have k : 2^63 ≤ (t.«f_wall».toNat &&& u.«f_wall».toNat) ↔ (t.«f_wall».toNat &&& u.«f_wall».toNat).testBit 63 = true := by
    have z : (t.«f_wall».toNat &&& u.«f_wall».toNat) < 2^64 := Nat.lt_of_le_of_lt Nat.and_le_left x
    rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
  rw [k, Nat.testBit_and, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]; simp; omega

theorem raw_before (t u : T) : Callee5.implementation t u = before t u := by
  unfold Callee5.implementation before Vergo.Time.compare order; simp only [hide_eq]
  rw [show Callee5.Callee0.implementation t = second t from raw_sec t, show Callee5.Callee0.implementation u = second u from raw_sec u,
    show Callee5.Callee1.implementation t = nanosecond t from raw_nsec t, show Callee5.Callee1.implementation u = nanosecond u from raw_nsec u]
  simp only [both]
  by_cases m : mono t ∧ mono u
  · simp only [if_pos m]; repeat' split
    all_goals simp only [decide_eq_decide, Bool.true_eq, Bool.false_eq, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | omega | (simp_all; done) | (simp_all; omega) | (trace_state; omega)
  · simp only [if_neg m]; repeat' split
    all_goals simp only [decide_eq_decide, Bool.true_eq, Bool.false_eq, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | omega | (simp_all; done) | (simp_all; omega) | (trace_state; omega)

theorem raw_equal (t u : T) : Callee4.implementation t u = equal t u := by
  unfold Callee4.implementation equal Vergo.Time.compare order; simp only [hide_eq]
  rw [show Callee4.Callee0.implementation t = second t from raw_sec t, show Callee4.Callee0.implementation u = second u from raw_sec u,
    show Callee4.Callee1.implementation t = nanosecond t from raw_nsec t, show Callee4.Callee1.implementation u = nanosecond u from raw_nsec u]
  simp only [both]
  by_cases m : mono t ∧ mono u
  · simp only [if_pos m]; repeat' split
    all_goals simp only [decide_eq_decide, Bool.true_eq, Bool.false_eq, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | omega | (simp_all; done) | (simp_all; omega) | (trace_state; omega)
  · simp only [if_neg m]; repeat' split
    all_goals simp only [decide_eq_decide, Bool.true_eq, Bool.false_eq, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | omega | (simp_all; done) | (simp_all; omega) | (trace_state; omega)

theorem raw_subMono (t u : Int) (h : InRange t) (k : InRange u) : Callee0.implementation t u =
    if t - u < -9223372036854775808 then -9223372036854775808 else if 9223372036854775807 < t - u then 9223372036854775807 else t - u := by
  unfold InRange at *
  have ee : (BitVec.ofInt 64 (t - u)).toInt = if t - u < -9223372036854775808 then t - u + 2^64 else if 9223372036854775807 < t - u then t - u - 2^64 else t - u := by
    rw [BitVec.toInt_ofInt, Int.bmod_def]; split <;> split <;> (try split) <;> omega
  unfold Callee0.implementation; rw [ee]
  repeat' split
  all_goals omega

theorem raw_sub (t u : T) (h : Valid t) (k : Valid u) : implementation t u = sub t u := by
  unfold implementation sub; simp only [hide_eq]
  simp only [both, eq_true (And.intro h k), if_true, raw_sec, raw_nsec]
  by_cases m : mono t ∧ mono u
  · rw [if_pos m, show gap t u = t.«f_ext» - u.«f_ext» from if_pos m]; exact raw_subMono _ _ h.2.2 k.2.2
  · rw [if_neg m, show gap t u = total t - total u from if_neg m]
    have a := h.1; have b := k.1
    have c : 0 ≤ nanosecond t := by unfold nanosecond; omega
    have d : 0 ≤ nanosecond u := by unfold nanosecond; omega
    have n32 : (BitVec.ofInt 32 (nanosecond t - nanosecond u)).toInt = nanosecond t - nanosecond u := by
      rw [BitVec.toInt_ofInt, Int.bmod_def]; omega
    have w : (BitVec.ofInt 64 ((BitVec.ofInt 64 ((BitVec.ofInt 64 (second t - second u)).toInt * 1000000000)).toInt + (nanosecond t - nanosecond u))).toInt
        = (BitVec.ofInt 64 (total t - total u)).toInt := by
      rw [total_eq, total_eq]
      simp only [BitVec.toInt_ofInt, Int.bmod_def]; omega
    rw [n32, w]
    have r : InRange (BitVec.ofInt 64 (total t - total u)).toInt := by
      unfold InRange; rw [BitVec.toInt_ofInt, Int.bmod_def]; omega
    have e : InRange (total t - total u) → (BitVec.ofInt 64 (total t - total u)).toInt = total t - total u := wrap_id
    have ne : ¬ InRange (total t - total u) → (BitVec.ofInt 64 (total t - total u)).toInt ≠ total t - total u := by
      intro x y; rw [← y] at x; exact x r
    generalize (BitVec.ofInt 64 (total t - total u)).toInt = g at *
    have ⟨v, spec⟩ := add_spec u g k r
    rw [raw_add u g k r, raw_equal, raw_before, equal_gap v h, before_gap h k]
    have t1 := total_range h; have t2 := total_range k
    have ma : ¬ (mono (add u g) ∧ mono t) := fun x => m ⟨x.2, by rcases spec with y | y; exact y.1; exact absurd x.1 y.2.1⟩
    rw [show gap (add u g) t = total (add u g) - total t from if_neg ma, show gap t u = total t - total u from if_neg m]
    by_cases f : InRange (total t - total u)
    · have e := e f
      have : total (add u g) - total t = 0 := by rcases spec with y | y <;> omega
      unfold InRange at f
      simp only [this, decide_true, if_true]; rw [if_neg (by omega), if_neg (by omega)]; exact e
    · have ne := ne f
      have : ¬ total (add u g) - total t = 0 := by unfold InRange at *; rcases spec with y | y <;> omega
      unfold InRange at f
      simp only [this, decide_false, Bool.false_eq_true, if_false, decide_eq_true_eq]
      repeat' split
      all_goals omega

end Source.Sub
open Source.Sub (T raw_sec raw_nsec raw_strip both wrap_id flag)

theorem Source.After.proved (t u : T) : Source.After.implementation t u = after t u := by
  unfold Source.After.implementation after Vergo.Time.compare order; simp only [hide_eq]
  rw [show Callee0.implementation t = second t from raw_sec t, show Callee0.implementation u = second u from raw_sec u,
    show Callee1.implementation t = nanosecond t from raw_nsec t, show Callee1.implementation u = nanosecond u from raw_nsec u]
  simp only [both]
  by_cases m : mono t ∧ mono u
  · simp only [if_pos m]; repeat' split
    all_goals simp only [decide_eq_decide, Bool.true_eq, Bool.false_eq, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | omega | (simp_all; done) | (simp_all; omega) | (trace_state; omega)
  · simp only [if_neg m]; repeat' split
    all_goals simp only [decide_eq_decide, Bool.true_eq, Bool.false_eq, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | omega | (simp_all; done) | (simp_all; omega) | (trace_state; omega)

theorem Source.Compare.proved (t u : T) : Source.Compare.implementation t u = Vergo.Time.compare t u := by
  unfold Source.Compare.implementation Vergo.Time.compare order; simp only [hide_eq]
  rw [show Callee0.implementation t = second t from raw_sec t, show Callee0.implementation u = second u from raw_sec u,
    show Callee1.implementation t = nanosecond t from raw_nsec t, show Callee1.implementation u = nanosecond u from raw_nsec u]
  simp only [both]
  by_cases m : mono t ∧ mono u
  · simp only [if_pos m]; repeat' split
    all_goals first | rfl | omega
  · simp only [if_neg m]; repeat' split
    all_goals first | rfl | omega

theorem Source.IsZero.proved (t : T) (h : Valid t) : Source.IsZero.implementation t = isZero t := by
  unfold Source.IsZero.implementation isZero; simp only [hide_eq]; rw [if_pos h]
  have a := h.1; have b := h.2.1
  have e : t.«f_wall» = 0 ↔ t.«f_wall».toNat = 0 := by rw [BitVec.toNat_eq]; exact Iff.rfl
  have z : (t.«f_wall».toNat = 0 ∧ t.«f_ext» = 0) ↔ total t = 0 := by
    by_cases m : mono t
    · have := total_mono h m; unfold mono at m; omega
    · have s : second t = t.«f_ext» := if_neg m
      have w := b.resolve_left m
      have n : nanosecond t = t.«f_wall».toNat := by unfold nanosecond; omega
      rw [total_eq, s, n]; omega
  simp only [e, ← z]
  by_cases w : t.«f_wall».toNat = 0 <;> simp [w]

theorem sec_eq (t : T) (h : Valid t) : second t = total t / 1000000000 ∧ nanosecond t = total t % 1000000000 ∧ 0 ≤ nanosecond t := by
  have a := h.1
  have c : 0 ≤ nanosecond t := by unfold nanosecond; omega
  rw [total_eq]; omega

theorem Source.ToUnix.proved (t : T) (h : Valid t) : Source.ToUnix.implementation t = unix t := by
  unfold Source.ToUnix.implementation Callee0.implementation unix wrap64; simp only [hide_eq]
  rw [if_pos h, show Callee0.Callee0.implementation t = second t from raw_sec t, (sec_eq t h).1]
  congr 2; omega

macro "wraps" : tactic => `(tactic| (simp only [BitVec.toInt_ofInt, Int.bmod_def]; omega))

theorem Source.ToMilli.proved (t : T) (h : Valid t) : Source.ToMilli.implementation t = unixMilli t := by
  have ⟨a, b, c⟩ := sec_eq t h
  unfold Source.ToMilli.implementation Callee0.implementation unixMilli wrap64; simp only [hide_eq]
  rw [if_pos h, show Callee0.Callee0.implementation t = second t from raw_sec t, show Callee1.implementation t = nanosecond t from raw_nsec t,
    Int.tdiv_eq_ediv_of_nonneg c, a, b]
  wraps

theorem Source.ToMicro.proved (t : T) (h : Valid t) : Source.ToMicro.implementation t = unixMicro t := by
  have ⟨a, b, c⟩ := sec_eq t h
  unfold Source.ToMicro.implementation Callee0.implementation unixMicro wrap64; simp only [hide_eq]
  rw [if_pos h, show Callee0.Callee0.implementation t = second t from raw_sec t, show Callee1.implementation t = nanosecond t from raw_nsec t,
    Int.tdiv_eq_ediv_of_nonneg c, a, b]
  wraps

theorem Source.ToNano.proved (t : T) (h : Valid t) : Source.ToNano.implementation t = unixNano t := by
  have ⟨a, b, c⟩ := sec_eq t h
  unfold Source.ToNano.implementation Callee0.implementation unixNano wrap64; simp only [hide_eq]
  rw [if_pos h, show Callee0.Callee0.implementation t = second t from raw_sec t, show Callee1.implementation t = nanosecond t from raw_nsec t, a, b]
  wraps

theorem moved_eq (t : T) (l : BitVec 64) (h : Valid t) : moved t l = zoned (Source.Sub.Callee3.Callee2.implementation t) l := by
  unfold moved; rw [hide_eq, if_pos h, raw_strip t h]; rfl

theorem Source.UTC.proved (t : T) (h : Valid t) : Source.UTC.implementation t = utc t :=
  (moved_eq t 0 h).symm

theorem Source.Local.proved (t : T) (h : Valid t) : Source.Local.implementation t = loc t :=
  (moved_eq t 2 h).symm

theorem Source.Nanosecond.proved (t : T) (_ : Valid t) : Source.Nanosecond.implementation t = nano t := by
  unfold nano; rw [hide_eq]; exact raw_nsec t

theorem made (sec nsec : Int) (l : BitVec 64) (h : 0 ≤ nsec ∧ nsec < 1000000000) :
    (TIME.mk (BitVec.ofInt 64 nsec) sec l) = zoned (wall (sec * 1000000000 + nsec)) l := by
  unfold wall zoned
  rw [show (sec * 1000000000 + nsec) % 1000000000 = nsec by omega, show (sec * 1000000000 + nsec) / 1000000000 = sec by omega]
  congr 1; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega

theorem Source.FromUnix.proved (sec nsec : Int) (h : InRange sec) (k : InRange nsec) :
    Source.FromUnix.implementation sec nsec = fromUnix sec nsec := by
  unfold fromUnix; rw [hide_eq, if_pos ⟨h, k⟩]
  have k' := k; unfold InRange at k'
  have tm := Int.tmod_add_tdiv nsec 1000000000
  have rr : -1000000000 < Int.tmod nsec 1000000000 ∧ Int.tmod nsec 1000000000 < 1000000000 :=
    ⟨by have := Int.lt_tmod_of_pos nsec (show (0:Int) < 1000000000 by decide); omega, Int.tmod_lt_of_pos nsec (by decide)⟩
  have sg : (0 ≤ nsec → 0 ≤ Int.tmod nsec 1000000000) ∧ (nsec < 0 → Int.tmod nsec 1000000000 ≤ 0) :=
    ⟨Int.tmod_nonneg _, fun n => by have := Int.neg_tmod nsec 1000000000; have := Int.tmod_nonneg (a := -nsec) 1000000000 (by omega); omega⟩
  have q : (BitVec.ofInt 64 (Int.tdiv nsec 1000000000)).toInt = Int.tdiv nsec 1000000000 := wrap_id (by unfold InRange; omega)
  have p : (BitVec.ofInt 64 (Int.tdiv nsec 1000000000 * 1000000000)).toInt = Int.tdiv nsec 1000000000 * 1000000000 := wrap_id (by unfold InRange; omega)
  have r : (BitVec.ofInt 64 (nsec - Int.tdiv nsec 1000000000 * 1000000000)).toInt = Int.tmod nsec 1000000000 := by
    rw [wrap_id (by unfold InRange; omega)]; omega
  have w32 : ∀ x : Int, 0 ≤ x → x < 1000000000 → (BitVec.ofInt 32 x).toInt = x := by
    intro x _ _; rw [BitVec.toInt_ofInt, Int.bmod_def]; omega
  have join : ∀ s n : Int, 0 ≤ n → n < 1000000000 → s = wrap64 (sec + nsec / 1000000000 + 62135596800) → n = nsec % 1000000000 →
      (TIME.mk (BitVec.ofInt 64 n) s 2) = zoned (wall (wrap64 (sec + nsec / 1000000000 + 62135596800) * 1000000000 + nsec % 1000000000)) 2 := by
    intro s n a b c d; rw [made s n 2 ⟨a, b⟩, c, ← d]
  unfold Source.FromUnix.implementation Callee0.implementation
  simp only [q, p, r]
  repeat' split
  all_goals first
    | (exfalso; omega)
    | (try rw [wrap_id (x := 1000000000 + Int.tmod nsec 1000000000) (by unfold InRange; omega)]
       rw [w32 _ (by omega) (by omega)]
       refine join _ _ (by omega) (by omega) ?_ (by omega)
       unfold wrap64; wraps)

theorem Source.FromMilli.proved (msec : Int) (h : InRange msec) : Source.FromMilli.implementation msec = fromMilli msec := by
  have h' := h; unfold InRange at h'
  have tm := Int.tmod_add_tdiv msec 1000
  have rr : -1000 < Int.tmod msec 1000 ∧ Int.tmod msec 1000 < 1000 :=
    ⟨by have := Int.lt_tmod_of_pos msec (show (0:Int) < 1000 by decide); omega, Int.tmod_lt_of_pos msec (by decide)⟩
  unfold Source.FromMilli.implementation
  have a : (BitVec.ofInt 64 (Int.tdiv msec 1000)).toInt = Int.tdiv msec 1000 := wrap_id (by unfold InRange; omega)
  have b : (BitVec.ofInt 64 (Int.tmod msec 1000)).toInt = Int.tmod msec 1000 := wrap_id (by unfold InRange; omega)
  have c : (BitVec.ofInt 64 (Int.tmod msec 1000 * 1000000)).toInt = Int.tmod msec 1000 * 1000000 := wrap_id (by unfold InRange; omega)
  rw [a, b, c]
  refine (Source.FromUnix.proved _ _ (by unfold InRange; omega) (by unfold InRange; omega)).trans ?_
  unfold fromUnix fromMilli; simp only [hide_eq]
  rw [if_pos ⟨by unfold InRange; omega, by unfold InRange; omega⟩, if_pos h]
  congr 2; unfold wrap64; rw [wrap_id (by unfold InRange; omega)]; omega

theorem Source.Add.proved (t : T) (d : Int) (h : Valid t) (k : InRange d) :
    Source.Sub.Callee3.implementation t d = add t d := Source.Sub.raw_add t d h k

theorem Source.Before.proved (t u : T) :
    Source.Sub.Callee5.implementation t u = before t u := Source.Sub.raw_before t u

theorem Source.Equal.proved (t u : T) :
    Source.Sub.Callee4.implementation t u = equal t u := Source.Sub.raw_equal t u

theorem Source.Sub.proved (t u : T) (h : Valid t) (k : Valid u) :
    Source.Sub.implementation t u = sub t u := Source.Sub.raw_sub t u h k
