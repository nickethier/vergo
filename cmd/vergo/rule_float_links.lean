/-! The definitions in a model and those in RuleFloat are the same. -/
namespace SameFloats
theorem size (a b c d e g n : Nat) : Vergo.Float.size ⟨a,b,c,d,e,g⟩ n = RuleFloat.Float.size ⟨a,b,c,d,e,g⟩ n := rfl
theorem log2 : ∀ i n, Vergo.Float.log2 i n = RuleFloat.Float.log2 i n
  | 0, _ => rfl
  | i + 1, n => by unfold Vergo.Float.log2 RuleFloat.Float.log2; rw [log2 i, log2 i]
theorem round (a b c d e g m n : Nat) : Vergo.Float.round ⟨a,b,c,d,e,g⟩ m n = RuleFloat.Float.round ⟨a,b,c,d,e,g⟩ m n := by
  unfold Vergo.Float.round RuleFloat.Float.round; rw [log2]; rfl
theorem value (a b c d e g n : Nat) : Vergo.Float.value ⟨a,b,c,d,e,g⟩ n = RuleFloat.Float.value ⟨a,b,c,d,e,g⟩ n := rfl
theorem signs (a b c d e g m n : Nat) : Vergo.Float.signs ⟨a,b,c,d,e,g⟩ m n = RuleFloat.Float.signs ⟨a,b,c,d,e,g⟩ m n := rfl
theorem add (a b c d e g m n : Nat) : Vergo.Float.add ⟨a,b,c,d,e,g⟩ m n = RuleFloat.Float.add ⟨a,b,c,d,e,g⟩ m n := by
  unfold Vergo.Float.add RuleFloat.Float.add; simp only [round, value]
theorem mul (a b c d e g m n : Nat) : Vergo.Float.mul ⟨a,b,c,d,e,g⟩ m n = RuleFloat.Float.mul ⟨a,b,c,d,e,g⟩ m n := by
  unfold Vergo.Float.mul RuleFloat.Float.mul; simp only [round, size, signs]
theorem div (a b c d e g m n : Nat) : Vergo.Float.div ⟨a,b,c,d,e,g⟩ m n = RuleFloat.Float.div ⟨a,b,c,d,e,g⟩ m n := by
  unfold Vergo.Float.div RuleFloat.Float.div; simp only [round, size, signs]
theorem ofInt (a b c d e g : Nat) (v : Int) : Vergo.Float.ofInt ⟨a,b,c,d,e,g⟩ v = RuleFloat.Float.ofInt ⟨a,b,c,d,e,g⟩ v := by
  unfold Vergo.Float.ofInt RuleFloat.Float.ofInt; simp only [round]
theorem convert (a b c d e g a' b' c' d' e' g' n : Nat) :
    Vergo.Float.convert ⟨a,b,c,d,e,g⟩ ⟨a',b',c',d',e',g'⟩ n = RuleFloat.Float.convert ⟨a,b,c,d,e,g⟩ ⟨a',b',c',d',e',g'⟩ n := by
  unfold Vergo.Float.convert RuleFloat.Float.convert; simp only [round, size]
theorem truncate (a b c d e g n : Nat) : Vergo.Float.truncate ⟨a,b,c,d,e,g⟩ n = RuleFloat.Float.truncate ⟨a,b,c,d,e,g⟩ n := rfl
theorem down (a b c d e g n : Nat) : Vergo.Float.down ⟨a,b,c,d,e,g⟩ n = RuleFloat.Float.down ⟨a,b,c,d,e,g⟩ n := rfl
theorem up (a b c d e g n : Nat) : Vergo.Float.up ⟨a,b,c,d,e,g⟩ n = RuleFloat.Float.up ⟨a,b,c,d,e,g⟩ n := rfl
theorem half (a b c d e g n : Nat) : Vergo.Float.half ⟨a,b,c,d,e,g⟩ n = RuleFloat.Float.half ⟨a,b,c,d,e,g⟩ n := rfl
end SameFloats

-- What follows is repeated for each width.
theorem floatWIDTH_add (a b : BitVec WIDTH) : Vergo.FloatWIDTH.add a b = RuleFloat.FloatWIDTH.add a b :=
  congrArg (BitVec.ofNat WIDTH) (SameFloats.add ..)
theorem floatWIDTH_mul (a b : BitVec WIDTH) : Vergo.FloatWIDTH.mul a b = RuleFloat.FloatWIDTH.mul a b :=
  congrArg (BitVec.ofNat WIDTH) (SameFloats.mul ..)
theorem floatWIDTH_div (a b : BitVec WIDTH) : Vergo.FloatWIDTH.div a b = RuleFloat.FloatWIDTH.div a b :=
  congrArg (BitVec.ofNat WIDTH) (SameFloats.div ..)
theorem floatWIDTH_ofInt (v : Int) : Vergo.FloatWIDTH.ofInt v = RuleFloat.FloatWIDTH.ofInt v :=
  congrArg (BitVec.ofNat WIDTH) (SameFloats.ofInt ..)
theorem floatWIDTH_convert (a : BitVec OTHER) : Vergo.FloatWIDTH.ofFloatOTHER a = RuleFloat.FloatWIDTH.ofFloatOTHER a :=
  congrArg (BitVec.ofNat WIDTH) (SameFloats.convert ..)
theorem floatWIDTH_truncate (a : BitVec WIDTH) : Vergo.FloatWIDTH.truncate a = RuleFloat.FloatWIDTH.truncate a :=
  SameFloats.truncate ..
theorem floatWIDTH_fits (lo hi : Int) (a : BitVec WIDTH) : Vergo.FloatWIDTH.Fits lo hi a ↔
    RuleFloat.FloatWIDTH.size a < INF ∧ lo ≤ RuleFloat.FloatWIDTH.truncate a ∧ RuleFloat.FloatWIDTH.truncate a ≤ hi :=
  floatWIDTH_truncate a ▸ and_congr_left' Int.ofNat_lt.symm
theorem floatWIDTH_rank (a : BitVec WIDTH) : Vergo.Float.rank SIGN a.toNat = RuleFloat.FloatWIDTH.rank a := rfl
theorem floatWIDTH_nan (a : BitVec WIDTH) :
    Vergo.Float.isNaN SIGN INF a.toNat ↔ INF < RuleFloat.FloatWIDTH.size a := by
  unfold Vergo.Float.isNaN RuleFloat.FloatWIDTH.size; omega
