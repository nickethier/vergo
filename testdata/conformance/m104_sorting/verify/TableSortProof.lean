import Contract

theorem before (a b : GoRecords.«Row») : Callee0.Callee0.implementation a b = true ↔
    b.«f_Points» < a.«f_Points» ∨ b.«f_Points» = a.«f_Points» ∧ a.«f_Place» < b.«f_Place» := by
  unfold Callee0.Callee0.implementation
  split <;> simp only [decide_eq_true_eq] <;> omega

theorem proved : Contract := by
  intro t
  simp only [implementation, Callee0.implementation]
  have order : Vergo.Sort.Order (fun a b => Callee0.Callee0.implementation a b) t.«f_rows» := by
    constructor <;> simp only [← Bool.not_eq_true, before] <;> omega
  refine ⟨Vergo.Sort.stable_perm _ _ _, (Vergo.Sort.stable_ordered 4 order).imp fun h => ?_⟩
  simp only [← Bool.not_eq_true, before] at h
  omega
