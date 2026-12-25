import Model

-- Version writes "v", whose byte is 118, and the decimal digits without a zero
-- in front. The byte of "0" is 48.
def Contract : Prop :=
  ∀ n : BitVec 8, ∃ fuel, implementation n fuel = .done (118 ::
    if n.toNat < 10 then [48 + n]
    else if n.toNat < 100 then [48 + n / 10, 48 + n % 10]
    else [48 + n / 100, 48 + n / 10 % 10, 48 + n % 10])
