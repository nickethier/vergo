import Contract

open GoRecords Machine

private theorem signedReduction (x : Int) :
    (BitVec.ofInt _ x : Word).toInt = x.bmod wordModulus :=
  BitVec.toInt_ofInt x

private theorem signedPoint_eq_self (p : Point) (h : Signed p) :
    signedPoint (p.f_X, p.f_Y) = p := by
  obtain ⟨⟨xmin, xmax⟩, ⟨ymin, ymax⟩⟩ := h
  cases p
  simp only [signedPoint, Int.bmod_eq_of_le (m := wordModulus) xmin xmax,
    Int.bmod_eq_of_le (m := wordModulus) ymin ymax]

private theorem signedPoint_bounds (p : Int × Int) : Signed (signedPoint p) := by
  have positive : 0 < wordModulus := by decide
  exact ⟨⟨Int.le_bmod positive, Int.bmod_lt positive⟩,
    ⟨Int.le_bmod positive, Int.bmod_lt positive⟩⟩

private theorem step_signedPoint (p : Int × Int) (e : Event) :
    step (signedPoint p) e = signedPoint (exactStep p e) := by
  cases e <;>
    simp [step, dispatch, T_Add.implementation, T_Sub.implementation, T_Mul.implementation,
      exactStep, signedPoint, -BitVec.toInt_ofInt, signedReduction, Int.bmod_add_bmod, Int.bmod_sub_bmod,
      Int.bmod_mul_bmod]

theorem proved : Contract := by
  intro start events initial
  have trace :
      Vergo.Trace.run step start events =
        signedPoint (Vergo.Trace.run exactStep (start.f_X, start.f_Y) events) := by
    apply Vergo.Trace.related (R := fun p exact => p = signedPoint exact)
      (signedPoint_eq_self start initial).symm
    intro p exact e h
    rw [h, step_signedPoint]
  exact ⟨trace, trace.symm ▸ signedPoint_bounds _⟩
