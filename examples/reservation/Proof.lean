import Contract

open Machine

theorem effects (cap : Word) (s : State) (e : Event) (ok : Valid cap s) : Effect s e := by
  obtain ⟨_, total⟩ := ok
  cases e <;>
    simp only [Effect, dispatch, buckets, T_Reserve.implementation, T_Commit.implementation,
      T_Release.implementation, T_Cancel.implementation, gt_iff_lt, BitVec.lt_def]
  all_goals
    repeat' split
    all_goals
      try omega
      try simp only [Prod.mk.injEq, true_and]
      try rw [BitVec.toNat_add_of_lt (by omega)]
      try rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
      try simp only [eq_self, and_self]
      try exact ⟨trivial, rfl, trivial⟩

theorem invariant (cap : Word) : ∀ s e, Valid cap s → Valid cap (step s e) := by
  apply Machine.preserve
  all_goals
    intros
    rename_i ok
    obtain ⟨fixed, total⟩ := ok
    simp only [Valid, T_Reserve.implementation, T_Commit.implementation,
      T_Release.implementation, T_Cancel.implementation, gt_iff_lt, BitVec.lt_def]
    try split
    all_goals
      try dsimp
      have zero : (0 : Word).toNat = 0 := rfl
      try rw [BitVec.toNat_add_of_lt (by omega)]
      try rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
      exact ⟨fixed, by omega⟩

theorem proved : Contract := by
  refine ⟨?_, ?_, ?_⟩
  · intro cap s events ok
    exact Vergo.Trace.allSteps ok (invariant cap) (effects cap) events
  · intro cap s events ok
    exact Vergo.Trace.invariant ok (invariant cap) events
  · intro cap events
    apply Vergo.Trace.invariant _ (invariant cap)
    simp [Valid, initial]
