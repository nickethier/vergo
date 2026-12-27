import Std

/- Sorting with a comparison that does not see all of an element. The high 32 bits
of an element are its key, and the low 32 bits can tell equal keys apart. -/
namespace SortKey

def key (x : Nat) : Nat := x >>> 32

def keys (xs : List Nat) : List Nat := xs.map key

@[simp] theorem key_zero : key 0 = 0 := rfl

@[simp] theorem length_keys (xs : List Nat) : (keys xs).length = xs.length := by simp [keys]

theorem keys_getElem? (xs : List Nat) (i : Nat) : (keys xs)[i]? = xs[i]?.map key := by simp [keys]

/-- Reading a key past the end gives 0, as reading an element does. -/
theorem read_keys (xs : List Nat) (i : Nat) : (keys xs)[i]?.getD 0 = key (xs[i]?.getD 0) := by
  rw [keys_getElem?]; cases xs[i]? <;> rfl

theorem keys_set (xs : List Nat) (i v : Nat) : keys (xs.set i v) = (keys xs).set i (key v) := by
  simp [keys, List.map_set]

/-- Exchanging two elements exchanges their keys. -/
theorem keys_swap (xs : List Nat) (i j : Nat) :
    keys ((xs.set i (xs[j]?.getD 0)).set j (xs[i]?.getD 0)) =
      ((keys xs).set i ((keys xs)[j]?.getD 0)).set j ((keys xs)[i]?.getD 0) := by
  rw [keys_set, keys_set, read_keys, read_keys]

theorem keys_take (xs : List Nat) (n : Nat) : keys (xs.take n) = (keys xs).take n := by
  simp [keys, List.map_take]

theorem keys_drop (xs : List Nat) (n : Nat) : keys (xs.drop n) = (keys xs).drop n := by
  simp [keys, List.map_drop]

theorem keys_perm {xs ys : List Nat} (h : xs.Perm ys) : (keys xs).Perm (keys ys) := h.map key

end SortKey
