import Contract
open FloatWhole

theorem trunc_eq {w : Nat} (hw : w = 32 ∨ w = 64) (x : BitVec 64) : trunc w x = Vergo.Float64.trunc x := by
  have ⟨s, m⟩ := trunc_parts hw x
  have down : Vergo.Float.down Vergo.Float.format64 (mag x) = drop (mag x) := (drop_eq _).symm
  have ⟨s', m'⟩ : (Vergo.Float64.trunc x).msb = x.msb ∧ mag (Vergo.Float64.trunc x) = _ :=
    sign_parts (p := Vergo.Float.down Vergo.Float.format64) (q := Vergo.Float.down Vergo.Float.format64) x
      (down ▸ drop_lt x) (down ▸ drop_lt x)
  refine ext (s.trans s'.symm) (m.trans (m'.trans ?_).symm)
  rw [down]; split <;> rfl

-- The width of a Go uint decides the size of the exponent.
theorem proved : Contract := by
  intro x
  first
  | exact trunc_eq (.inr rfl) x ▸ ⟨rfl, trunc_rounds (.inr rfl) x⟩
  | exact trunc_eq (.inl rfl) x ▸ ⟨rfl, trunc_rounds (.inl rfl) x⟩
