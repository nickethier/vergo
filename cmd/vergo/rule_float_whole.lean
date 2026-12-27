
/- Facts about math.Floor, math.Ceil, math.Trunc and math.Round, which Go has for
   64 bits only. -/
namespace RuleFloat.Float
theorem whole64 : format64.Whole := ⟨by decide, by decide⟩
theorem one64 : one format64 = 4607182418800017408 := by decide
theorem hidden64 : format64.hidden = 4503599627370496 := rfl
theorem down64 : Rounder format64 down := down_rounder good64 whole64
theorem up64 : Rounder format64 up := up_rounder good64 whole64
theorem half64 : Rounder format64 half := half_rounder good64 whole64 (by decide)
end RuleFloat.Float

namespace RuleFloat.Float64
open Float in
/-- What each fact below follows from, for a number n and its result r. -/
theorem whole_cases {p q : Format → Nat → Nat} (hp : Rounder format64 p) (hq : Rounder format64 q) (a : BitVec 64) :
    ∃ r, (BitVec.ofNat 64 (Float.whole format64 p q a.toNat)).toNat = r ∧ r = Float.whole format64 p q a.toNat ∧
      ((a.toNat < 9223372036854775808 ∧ r = p format64 a.toNat ∧ r < 9223372036854775808 ∧ (9218868437227405312 ≤ a.toNat → r = a.toNat) ∧ (a.toNat < 9218868437227405312 → r < 9218868437227405312) ∧
        (4607182418800017408 ≤ a.toNat → 4607182418800017408 ≤ r) ∧ (a.toNat = 0 → r = 0)) ∨
      (9223372036854775808 ≤ a.toNat ∧ r = 9223372036854775808 + q format64 (a.toNat - 9223372036854775808) ∧ r < 2 * 9223372036854775808 ∧ (9218868437227405312 ≤ a.toNat - 9223372036854775808 → r = a.toNat) ∧
        (a.toNat - 9223372036854775808 < 9218868437227405312 → r < 9223372036854775808 + 9218868437227405312) ∧ (4607182418800017408 ≤ a.toNat - 9223372036854775808 → 9223372036854775808 + 4607182418800017408 ≤ r) ∧ (a.toNat = 9223372036854775808 → r = 9223372036854775808))) := by
  have h := whole_facts good64 whole64 hp hq a.isLt
  simp only [show format64.sign = 9223372036854775808 from rfl, show format64.inf = 9218868437227405312 from rfl, one64] at h
  have lt : Float.whole format64 p q a.toNat < 2 ^ 64 := by
    rcases h with ⟨_, e, h, _⟩ | ⟨_, e, h, _⟩ <;> rw [e] <;> omega
  refine ⟨_, Nat.mod_eq_of_lt lt, rfl, ?_⟩
  rcases h with ⟨a, e, h, i, j, k, z⟩ | ⟨a, e, h, i, j, k, z⟩ <;> rw [e]
  · exact .inl ⟨a, rfl, h, i, j, k, fun c => by rw [c]; exact z⟩
  · refine .inr ⟨a, rfl, by omega, fun c => by have := i c; omega, fun c => by have := j c; omega, fun c => by have := k c; omega, fun c => ?_⟩
    rw [c, Nat.sub_self, z]

theorem floor_facts (a : BitVec 64) :
    (9218868437227405312 < size (floor a) ↔ 9218868437227405312 < size a) ∧
    (size (floor a) ≤ 9218868437227405312 →
      (0 ≤ rank a → 0 ≤ rank (floor a)) ∧ (rank a ≤ 0 → rank (floor a) ≤ 0) ∧
      (size a < 9218868437227405312 → size (floor a) < 9218868437227405312) ∧ (size a = 9218868437227405312 → rank (floor a) = rank a) ∧
      (4607182418800017408 ≤ rank a → 4607182418800017408 ≤ rank (floor a)) ∧ (rank a ≤ -4607182418800017408 → rank (floor a) ≤ -4607182418800017408) ∧
      rank (floor a) ≤ rank a ∧ (rank a < 4607182418800017408 → rank (floor a) ≤ 0) ∧ (rank a < 0 → rank (floor a) ≤ -4607182418800017408)) := by
  obtain ⟨r, e, _, h⟩ := whole_cases Float.down64 Float.up64 a
  have e : (floor a).toNat = r := e
  have sa := rank_cases a; have s := rank_cases (floor a)
  have p := Float.down_le (f := Float.format64) a.toNat; have p' := Float.down_small (f := Float.format64) (n := a.toNat)
  have q := Float.le_up (f := Float.format64) (a.toNat - 9223372036854775808); have q' := Float.up_small (f := Float.format64) (n := (a.toNat - 9223372036854775808))
  rw [Float.one64] at p' q'
  unfold size
  rw [e] at s ⊢
  generalize rank a = A at *; generalize rank (floor a) = R at *
  omega

theorem floor_order (a b : BitVec 64) (_ : size (floor a) ≤ 9218868437227405312) (_ : size (floor b) ≤ 9218868437227405312) :
    (rank a ≤ rank b → rank (floor a) ≤ rank (floor b)) ∧ (rank b ≤ rank a → rank (floor b) ≤ rank (floor a)) := by
  have e (c : BitVec 64) : (floor c).toNat = Float.whole Float.format64 Float.down Float.up c.toNat := by
    obtain ⟨_, h, e, _⟩ := whole_cases Float.down64 Float.up64 c; exact h.trans e
  unfold rank; rw [e, e]
  exact ⟨Float.whole_mono Float.good64 Float.whole64 Float.down64 Float.up64 a.isLt b.isLt,
    Float.whole_mono Float.good64 Float.whole64 Float.down64 Float.up64 b.isLt a.isLt⟩

theorem ceil_facts (a : BitVec 64) :
    (9218868437227405312 < size (ceil a) ↔ 9218868437227405312 < size a) ∧
    (size (ceil a) ≤ 9218868437227405312 →
      (0 ≤ rank a → 0 ≤ rank (ceil a)) ∧ (rank a ≤ 0 → rank (ceil a) ≤ 0) ∧
      (size a < 9218868437227405312 → size (ceil a) < 9218868437227405312) ∧ (size a = 9218868437227405312 → rank (ceil a) = rank a) ∧
      (4607182418800017408 ≤ rank a → 4607182418800017408 ≤ rank (ceil a)) ∧ (rank a ≤ -4607182418800017408 → rank (ceil a) ≤ -4607182418800017408) ∧
      rank a ≤ rank (ceil a) ∧ (-4607182418800017408 < rank a → 0 ≤ rank (ceil a)) ∧ (0 < rank a → 4607182418800017408 ≤ rank (ceil a))) := by
  obtain ⟨r, e, _, h⟩ := whole_cases Float.up64 Float.down64 a
  have e : (ceil a).toNat = r := e
  have sa := rank_cases a; have s := rank_cases (ceil a)
  have p := Float.le_up (f := Float.format64) a.toNat; have p' := Float.up_small (f := Float.format64) (n := a.toNat)
  have q := Float.down_le (f := Float.format64) (a.toNat - 9223372036854775808); have q' := Float.down_small (f := Float.format64) (n := (a.toNat - 9223372036854775808))
  rw [Float.one64] at p' q'
  unfold size
  rw [e] at s ⊢
  generalize rank a = A at *; generalize rank (ceil a) = R at *
  omega

theorem ceil_order (a b : BitVec 64) (_ : size (ceil a) ≤ 9218868437227405312) (_ : size (ceil b) ≤ 9218868437227405312) :
    (rank a ≤ rank b → rank (ceil a) ≤ rank (ceil b)) ∧ (rank b ≤ rank a → rank (ceil b) ≤ rank (ceil a)) := by
  have e (c : BitVec 64) : (ceil c).toNat = Float.whole Float.format64 Float.up Float.down c.toNat := by
    obtain ⟨_, h, e, _⟩ := whole_cases Float.up64 Float.down64 c; exact h.trans e
  unfold rank; rw [e, e]
  exact ⟨Float.whole_mono Float.good64 Float.whole64 Float.up64 Float.down64 a.isLt b.isLt,
    Float.whole_mono Float.good64 Float.whole64 Float.up64 Float.down64 b.isLt a.isLt⟩

theorem trunc_facts (a : BitVec 64) :
    (9218868437227405312 < size (trunc a) ↔ 9218868437227405312 < size a) ∧
    (size (trunc a) ≤ 9218868437227405312 →
      (0 ≤ rank a → 0 ≤ rank (trunc a)) ∧ (rank a ≤ 0 → rank (trunc a) ≤ 0) ∧
      (size a < 9218868437227405312 → size (trunc a) < 9218868437227405312) ∧ (size a = 9218868437227405312 → rank (trunc a) = rank a) ∧
      (4607182418800017408 ≤ rank a → 4607182418800017408 ≤ rank (trunc a)) ∧ (rank a ≤ -4607182418800017408 → rank (trunc a) ≤ -4607182418800017408) ∧
      size (trunc a) ≤ size a ∧ (size a < 4607182418800017408 → rank (trunc a) = 0)) := by
  obtain ⟨r, e, _, h⟩ := whole_cases Float.down64 Float.down64 a
  have e : (trunc a).toNat = r := e
  have sa := rank_cases a; have s := rank_cases (trunc a)
  have p := Float.down_le (f := Float.format64) a.toNat; have p' := Float.down_small (f := Float.format64) (n := a.toNat)
  have q := Float.down_le (f := Float.format64) (a.toNat - 9223372036854775808); have q' := Float.down_small (f := Float.format64) (n := (a.toNat - 9223372036854775808))
  rw [Float.one64] at p' q'
  unfold size
  rw [e] at s ⊢
  generalize rank a = A at *; generalize rank (trunc a) = R at *
  omega

theorem trunc_order (a b : BitVec 64) (_ : size (trunc a) ≤ 9218868437227405312) (_ : size (trunc b) ≤ 9218868437227405312) :
    (rank a ≤ rank b → rank (trunc a) ≤ rank (trunc b)) ∧ (rank b ≤ rank a → rank (trunc b) ≤ rank (trunc a)) := by
  have e (c : BitVec 64) : (trunc c).toNat = Float.whole Float.format64 Float.down Float.down c.toNat := by
    obtain ⟨_, h, e, _⟩ := whole_cases Float.down64 Float.down64 c; exact h.trans e
  unfold rank; rw [e, e]
  exact ⟨Float.whole_mono Float.good64 Float.whole64 Float.down64 Float.down64 a.isLt b.isLt,
    Float.whole_mono Float.good64 Float.whole64 Float.down64 Float.down64 b.isLt a.isLt⟩

theorem round_facts (a : BitVec 64) :
    (9218868437227405312 < size (round a) ↔ 9218868437227405312 < size a) ∧
    (size (round a) ≤ 9218868437227405312 →
      (0 ≤ rank a → 0 ≤ rank (round a)) ∧ (rank a ≤ 0 → rank (round a) ≤ 0) ∧
      (size a < 9218868437227405312 → size (round a) < 9218868437227405312) ∧ (size a = 9218868437227405312 → rank (round a) = rank a) ∧
      (4607182418800017408 ≤ rank a → 4607182418800017408 ≤ rank (round a)) ∧ (rank a ≤ -4607182418800017408 → rank (round a) ≤ -4607182418800017408) ∧
      (size a < 4607182418800017408 → size (round a) ≤ 4607182418800017408) ∧ (size a < 4602678819172646912 → rank (round a) = 0) ∧ (4602678819172646912 ≤ size a → 4607182418800017408 ≤ size (round a))) := by
  obtain ⟨r, e, _, h⟩ := whole_cases Float.half64 Float.half64 a
  have e : (round a).toNat = r := e
  have sa := rank_cases a; have s := rank_cases (round a)
  have p' := Float.half_small (f := Float.format64) (n := a.toNat)
  have q' := Float.half_small (f := Float.format64) (n := (a.toNat - 9223372036854775808))
  rw [Float.one64, Float.hidden64] at p' q'
  unfold size
  rw [e] at s ⊢
  generalize rank a = A at *; generalize rank (round a) = R at *
  omega

theorem round_order (a b : BitVec 64) (_ : size (round a) ≤ 9218868437227405312) (_ : size (round b) ≤ 9218868437227405312) :
    (rank a ≤ rank b → rank (round a) ≤ rank (round b)) ∧ (rank b ≤ rank a → rank (round b) ≤ rank (round a)) := by
  have e (c : BitVec 64) : (round c).toNat = Float.whole Float.format64 Float.half Float.half c.toNat := by
    obtain ⟨_, h, e, _⟩ := whole_cases Float.half64 Float.half64 c; exact h.trans e
  unfold rank; rw [e, e]
  exact ⟨Float.whole_mono Float.good64 Float.whole64 Float.half64 Float.half64 a.isLt b.isLt,
    Float.whole_mono Float.good64 Float.whole64 Float.half64 Float.half64 b.isLt a.isLt⟩
end RuleFloat.Float64
