import Contract

theorem low (b : BitVec 8) (small : b < 128#8) : b.setWidth 64 &&& 127#64 = b.setWidth 64 := by
  revert b
  decide

-- With a 32-bit int, the position of the reader goes through a conversion.
theorem start : (min (max (0 : Int) (-1)) 2147483647).bmod 4294967296 = 0 := by decide
theorem next : (min (max (1 : Int) (-1)) 2147483647).bmod 4294967296 = 1 := by decide

set_option linter.unusedSimpArgs false in
theorem proved : Contract := by
  intro fuel enough a b rest smallA smallB
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  replace smallA : a < 128#8 := smallA
  replace smallB : b < 128#8 := smallB
  have more : ¬ ((rest.length : Int) + 1 + 1 ≤ 0) := by omega
  have inside : (0 : Int) < rest.length + 1 + 1 := by omega
  have more' : ¬ ((rest.length : Int) + 1 + 1 ≤ 1) := by omega
  have inside' : (1 : Int) < rest.length + 1 + 1 := by omega
  simp +decide [implementation, ran1, Callee1.ran0, Callee0.implementation, Callee1.implementation, Callee1.Callee0.implementation,
    Callee1.Callee0.entry, Callee1.Callee0.run, Callee1.Callee0.step, Callee1.Callee0.Callee0.implementation,
    Vergo.Outcome.bindOr, Vergo.Run.bind, start, next, more, inside, more', inside', smallA, smallB, low a smallA, low b smallB]
