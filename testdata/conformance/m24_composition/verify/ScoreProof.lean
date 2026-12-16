import Contract

theorem proved : Contract := by
  intro xs x extra
  have h : implementation xs x 3 =
      match xs with
      | a :: b :: _ => .done (counted (counted x a) b)
      | _ => .panic := by
    match xs with
    | [] => rfl
    | [a] => by_cases ha : a = 0#8 <;> simp [implementation, entry, run, step, ha]
    | a :: b :: rest =>
      have h0 : (0 : Int) < (rest.length : Int) + 1 + 1 := by omega
      have h1 : (1 : Int) < (rest.length : Int) + 1 + 1 := by omega
      by_cases ha : a = 0#8 <;> by_cases hb : b = 0#8 <;>
        simp [h0, h1, implementation, entry, run, step, ha, hb, counted, Callee0.implementation]
  exact (implementation_stable xs x 3 extra (by rw [h]; split <;> simp)).trans h
