import Contract

-- When a number differs, decide would print a term that is too deep for Lean.
local macro "calculate" : tactic => `(tactic| first | decide +kernel | fail "another number")

private theorem below (f : Vergo.Float.Format) (n : Nat) : Vergo.Float.down f n ≤ n := by
  unfold Vergo.Float.down Vergo.Float.multiple
  split <;> omega

private theorem notAbove (x : BitVec 64) (number : Vergo.Float64.le 0 x) (positive : x.toNat < 2 ^ 63) :
    Vergo.Float64.le (Vergo.Float64.floor x) x := by
  have h := below Vergo.Float.format64 x.toNat
  have floor : (Vergo.Float64.floor x).toNat = Vergo.Float.down Vergo.Float.format64 x.toNat := by
    have : x.toNat < Vergo.Float.format64.sign := positive
    rw [Vergo.Float64.floor, Vergo.Float.whole, if_pos this, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [Vergo.Float64.le, Vergo.Float.le, Vergo.Float.isNaN, Vergo.Float.rank, floor] at number ⊢
  repeat' split
  all_goals omega

theorem proved : Contract :=
  ⟨fun distance step number positive => notAbove (Vergo.Float64.div distance step) number positive, by calculate, by calculate⟩
