import Contract

open Machine

private theorem oneStep (s : State) (e : Event) : pack (step s e) = spec (pack s) e := by
  cases e <;> simp only [step, dispatch, spec, pack, T_and.implementation,
    T_or.implementation, T_xor.implementation, T_addOne.implementation,
    T_not.implementation, T_subOne.implementation]
  case on_and => exact BitVec.and_append.symm
  case on_or => exact BitVec.or_append.symm
  case on_xor => exact BitVec.xor_append.symm
  case on_not => exact BitVec.not_append.symm
  case on_addOne => exact Vergo.WordArithmetic.appendAddOne s.f_hi s.f_lo
  case on_subOne => exact Vergo.WordArithmetic.appendSubOne s.f_hi s.f_lo

theorem proved : Contract := by
  intro s es
  apply Vergo.Trace.related (R := fun s x => pack s = x) rfl
  intro a b e h
  exact h ▸ oneStep a e
