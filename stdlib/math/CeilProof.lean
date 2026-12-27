import Contract
open FloatWhole FloatStep

-- Ceil calls ceil (Callee1), which calls Floor (Callee0), which calls floor (Callee1),
-- because these targets have no assembly for them. floor calls Modf (Callee2).
theorem ceil_model {w : Nat} {x : BitVec 64}
    (h : Callee1.Callee0.Callee1.implementation (Vergo.Float64.neg x) = .done (floor w (Vergo.Float64.neg x))) :
    implementation x = .done (Vergo.Float64.neg (floor w (Vergo.Float64.neg x))) := by
  show Vergo.Outcome.bind (Vergo.Outcome.bind (Vergo.Outcome.bind
    (Callee1.Callee0.Callee1.implementation _) _) _) _ = _
  rw [h]; rfl

-- The width of a Go uint decides the size of the exponent in Modf.
theorem proved : Contract := by
  intro x
  first
  | exact ceil_eq (w := 64) (.inr rfl) x ▸ ⟨ceil_model (model_floor (w := 64) (modf := Callee1.Callee0.Callee1.Callee2.implementation)
      (fun _ => rfl) _), ceil_rounds (.inr rfl) x⟩
  | exact ceil_eq (w := 32) (.inl rfl) x ▸ ⟨ceil_model (model_floor (w := 32) (modf := Callee1.Callee0.Callee1.Callee2.implementation)
      (fun _ => rfl) _), ceil_rounds (.inl rfl) x⟩
