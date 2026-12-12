package bsearch

import "fmt"

// Spec uses a target-dependent bound independent of the model's indexLimit.
// The midpoint proof must also cover sums that exceed the signed int range.
func Spec(bits int) string {
	if bits != 32 && bits != 64 {
		return ""
	}
	return fmt.Sprintf(`
def MidpointContract : Prop :=
  ∀ lo hi : Nat, lo ≤ hi → hi < %[1]d → midpoint lo hi = lo + (hi - lo) / 2

def Contract : Prop :=
  MidpointContract ∧
  ∀ (xs : List Nat) (key : Nat), xs.length < %[1]d → xs.Pairwise (· ≤ ·) →
    ∃ i found, implementation xs key = some (i, found) ∧ i ≤ xs.length ∧
      (∀ j : Fin xs.length, j.val < i → xs[j.val] < key) ∧
      (∀ j : Fin xs.length, i ≤ j.val → key ≤ xs[j.val]) ∧
      (found = true ↔ key ∈ xs)
`, uint64(1)<<(bits-1))
}
