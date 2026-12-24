import Contract

theorem proved : Contract := by
  intro code
  by_cases a : code = [69#8, 85#8, 82#8]
  · subst a; decide
  by_cases b : code = [85#8, 83#8, 68#8]
  · subst b; decide
  by_cases c : code = [71#8, 66#8, 80#8]
  · subst c; decide
  have a' := Ne.symm a
  have b' := Ne.symm b
  have c' := Ne.symm c
  simp [implementation, entry, run, step, a, b, c, a', b', c']
