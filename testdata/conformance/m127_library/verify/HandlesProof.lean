import Contract

theorem known (topic : List (BitVec 8)) : ∀ entries : List (List (BitVec 8) × GoRecords.«Element»),
    (entries.lookup topic).isSome = entries.any fun entry => entry.1 == topic
  | [] => rfl
  | (key, _) :: entries => by
    rw [List.lookup_cons, List.any_cons, ← known topic entries, Bool.beq_comm (a := key)]
    cases topic == key <;> rfl

theorem proved : Contract := by
  intro b topic
  simp [implementation, known]
