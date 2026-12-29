import Model
import Target

abbrev Part := GoRecords.«part»

-- mem is the memory, with every array that the call can reach. A slice is a part of
-- it: its first element is at the place at, and there is room for cap elements.
def Inside (mem : List (BitVec 64)) (s : Part) : Prop :=
  0 ≤ s.f_at ∧ 0 ≤ s.f_len ∧ s.f_len ≤ s.f_cap ∧ s.f_at + s.f_cap ≤ mem.length

def elements (mem : List (BitVec 64)) (s : Part) : List (BitVec 64) :=
  (mem.drop s.f_at.toNat).take s.f_len.toNat

-- Insert panics if i is not a place in s. Otherwise it returns the elements of s
-- before i, those of v, and the rest of s. The slices s and v can share memory in
-- any way. The result has the elements that v had before the call.
--
-- Nothing changes in the old memory before the place i of s, or behind the last
-- element of the result.
--
-- The first bound says that the numbers fit an int. Fuel limits the steps that the
-- model may take.
def Contract : Prop :=
  ∀ (mem : List (BitVec 64)) (s v : Part) (i : Int),
    mem.length + s.f_len + v.f_len < Target.intLimit → Inside mem s → Inside mem v →
    ∃ enough, ∀ fuel, enough ≤ fuel →
      if 0 ≤ i ∧ i ≤ s.f_len then
        ∃ mem' result, implementation mem s i v fuel = .done mem' result ∧ Inside mem' result ∧
          elements mem' result = (elements mem s).take i.toNat ++ elements mem v ++ (elements mem s).drop i.toNat ∧
          ∀ k < mem.length, k < s.f_at + i ∨ s.f_at + s.f_len + v.f_len ≤ k → mem'[k]? = mem[k]?
      else implementation mem s i v fuel = .panic
