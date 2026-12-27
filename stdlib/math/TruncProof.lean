import Contract
open FloatWhole

-- The width of a Go uint decides the size of the exponent.
theorem proved : Contract := by
  intro x
  first
  | exact ⟨trunc 64 x, rfl, trunc_rounds (.inr rfl) x⟩
  | exact ⟨trunc 32 x, rfl, trunc_rounds (.inl rfl) x⟩
