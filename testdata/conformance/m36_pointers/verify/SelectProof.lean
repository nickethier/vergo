import Contract

set_option maxHeartbeats 2000000

theorem proved : Contract := by
  intro a b c x y z first second
  unfold implementation
  repeat' split
  all_goals unfold expected
  all_goals subst_vars
  all_goals
    simp_all only [↓reduceIte, ne_eq, not_true_eq_false, not_false_eq_true,
      and_true, and_false, Bool.false_eq_true, eq_self, eq_comm]
