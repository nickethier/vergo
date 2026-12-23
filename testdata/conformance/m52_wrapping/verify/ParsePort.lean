import Model

-- A nil error means that the port survived the conversion.
def Contract : Prop :=
  ∀ p : Int, ∃ port failed, implementation p = (port, failed) ∧
    (failed = false ↔ 1 ≤ p ∧ p ≤ 65535) ∧
    (failed = false → (port.toNat : Int) = p) ∧ (failed = true → port = 0)
