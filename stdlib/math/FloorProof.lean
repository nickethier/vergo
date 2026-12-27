import Contract
open FloatWhole FloatStep

-- Floor calls floor (Callee1), because these targets have no assembly for it.
-- floor calls Modf (Callee2).
theorem floor_model {w : Nat} {x : BitVec 64}
    (h : Callee1.implementation x = .done (floor w x)) : implementation x = .done (floor w x) := by
  show Vergo.Outcome.bind (Callee1.implementation x) _ = _
  rw [h]; rfl

-- The width of a Go uint decides the size of the exponent in Modf.
theorem proved : Contract := by
  intro x
  first
  | exact floor_eq (w := 64) (.inr rfl) x ▸ ⟨floor_model (model_floor (w := 64) (modf := Callee1.Callee2.implementation) (fun _ => rfl) x),
      floor_rounds (.inr rfl) x⟩
  | exact floor_eq (w := 32) (.inl rfl) x ▸ ⟨floor_model (model_floor (w := 32) (modf := Callee1.Callee2.implementation) (fun _ => rfl) x),
      floor_rounds (.inl rfl) x⟩
