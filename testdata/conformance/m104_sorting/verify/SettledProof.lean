import Contract

theorem insert_ties {α : Type} (le : α → α → Bool) (tied : α → Bool)
    (h : ∀ a b, tied a = true → tied b = true → le a b = true) (x : α) :
    ∀ ys : List α, (Vergo.Sort.insert le x ys).filter tied = (x :: ys).filter tied
  | [] => rfl
  | y :: ys => by
    unfold Vergo.Sort.insert
    split
    · rfl
    · rename_i later
      rw [List.filter_cons, insert_ties le tied h x ys]
      by_cases a : tied x = true <;> by_cases b : tied y = true
      · exact absurd (h x y a b) later
      all_goals simp only [List.filter_cons, a, b, if_true, if_false, Bool.false_eq_true]

theorem sort_ties {α : Type} (le : α → α → Bool) (tied : α → Bool)
    (h : ∀ a b, tied a = true → tied b = true → le a b = true) :
    ∀ xs : List α, (Vergo.Sort.sort le xs).filter tied = xs.filter tied
  | [] => rfl
  | x :: xs => by
    show (Vergo.Sort.insert le x (Vergo.Sort.sort le xs)).filter tied = _
    rw [insert_ties le tied h, List.filter_cons, List.filter_cons, sort_ties le tied h xs]

theorem before (a b : GoRecords.«Row») :
    decide (Callee0.Callee0.implementation a b < 0) = decide (b.«f_Points» < a.«f_Points») := by
  simp only [Callee0.Callee0.implementation, Callee0.Callee0.Callee0.implementation, Callee0.Callee0.Callee0.Callee0.implementation,
    ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
  split
  · simp [*]
  · split <;> simp [*]

theorem proved : Contract := by
  intro rows
  simp only [implementation, Callee0.implementation, List.nil_append, before]
  have order : Vergo.Sort.Order (fun a b : GoRecords.«Row» => decide (b.«f_Points» < a.«f_Points»)) rows := by
    constructor <;> simp only [decide_eq_false_iff_not, decide_eq_true_eq] <;> omega
  refine ⟨Vergo.Sort.stable_perm _ _ rows, ?_, fun points => ?_⟩
  · simpa only [decide_eq_false_iff_not, Int.not_lt] using Vergo.Sort.stable_ordered 2 order
  · rw [Vergo.Sort.stable_eq 2 order]
    exact sort_ties _ _ (fun a b x y => by simp only [beq_iff_eq] at x y; simp [x, y]) rows
