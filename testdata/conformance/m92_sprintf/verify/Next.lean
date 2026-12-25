import Model

-- The byte of "#" is 35. The number after the largest one is 0, whose byte is 48.
def Contract : Prop :=
  implementation 4294967295 = [35, 48] ∧ implementation 41 = [35, 52, 50]
