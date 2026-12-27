theorem float64_floor (a : BitVec 64) : Vergo.Float64.floor a = RuleFloat.Float64.floor a := by
  unfold Vergo.Float64.floor RuleFloat.Float64.floor Vergo.Float.whole RuleFloat.Float.whole
  unfold Vergo.Float.format64 RuleFloat.Float.format64
  simp only [SameFloats.down, SameFloats.up]
theorem float64_ceil (a : BitVec 64) : Vergo.Float64.ceil a = RuleFloat.Float64.ceil a := by
  unfold Vergo.Float64.ceil RuleFloat.Float64.ceil Vergo.Float.whole RuleFloat.Float.whole
  unfold Vergo.Float.format64 RuleFloat.Float.format64
  simp only [SameFloats.down, SameFloats.up]
theorem float64_trunc (a : BitVec 64) : Vergo.Float64.trunc a = RuleFloat.Float64.trunc a := by
  unfold Vergo.Float64.trunc RuleFloat.Float64.trunc Vergo.Float.whole RuleFloat.Float.whole
  unfold Vergo.Float.format64 RuleFloat.Float.format64
  simp only [SameFloats.down]
theorem float64_round (a : BitVec 64) : Vergo.Float64.round a = RuleFloat.Float64.round a := by
  unfold Vergo.Float64.round RuleFloat.Float64.round Vergo.Float.whole RuleFloat.Float.whole
  unfold Vergo.Float.format64 RuleFloat.Float.format64
  simp only [SameFloats.half]
