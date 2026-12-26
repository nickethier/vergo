import Contract

theorem called (d : GoRecords.«Decoder») (n : Int) :
    (Callee0.implementation d n).2.f_In.f_Data = d.f_In.f_Data ∧
    ((Callee0.implementation d n).1 = false → (Callee0.implementation d n).2 = d) := by
  unfold Callee0.implementation
  constructor <;> repeat (split <;> try simp)

theorem proved : Contract := by
  intro d n
  unfold implementation
  constructor
  · split <;> exact (called _ n).1
  · split
    · simp
    · rename_i stopped
      intro _
      have same := (called _ n).2 (eq_false_of_ne_true stopped)
      exact (congrArg GoRecords.«Decoder».f_In same :)
