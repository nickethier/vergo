import Contract

theorem low (b : BitVec 8) (small : b < 128#8) : b.setWidth 64 &&& 127#64 = b.setWidth 64 := by
  revert b
  decide

-- With a 32-bit int, the position of the reader goes through a conversion.
theorem start : (min (max (0 : Int) (-1)) 2147483647).bmod 4294967296 = 0 := by decide

set_option linter.unusedSimpArgs false in
theorem proved : Contract := by
  intro fuel enough
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  constructor
  · intro b rest small
    replace small : b < 128#8 := small
    have more : ¬ ((rest.length : Int) + 1 ≤ 0) := by omega
    have inside : (0 : Int) < rest.length + 1 := by omega
    simp +decide [implementation, ran1, Callee0.implementation, Callee1.implementation, Callee1.entry, Callee1.run,
      Callee1.step, Callee1.Callee0.implementation, Vergo.Outcome.bindOr, Vergo.Run.bind, start, more, inside, small, low b small]
  · rfl
