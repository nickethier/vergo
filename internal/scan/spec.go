package scan

import "fmt"

// Spec binds a reviewed contract to an implementation before proof tactics.
// Comparisons, selection and equality generalize from uint64 to all naturals.
// The bound is computed here independently of the renderer's indexLimit.
// Unused arguments take canonical values. False and true are encoded by 0 and 1.
func Spec(kind string, bits int) string {
	if bits != 32 && bits != 64 {
		return ""
	}
	var body, lemmas string
	switch kind {
	case "equal":
		body = `∀ (xs ys : List Nat), xs.length < %[1]d → ys.length < %[1]d →
    implementation xs ys 0 = .done (if xs = ys then 1 else 0)`
	case "index":
		body = `∀ (xs : List Nat) (key : Nat), xs.length < %[1]d →
    (implementation xs [] key = .done (-1) ∧ (∀ j : Fin xs.length, xs[j.val] ≠ key)) ∨
    (∃ i : Fin xs.length, implementation xs [] key = .done (Int.ofNat i.val) ∧
      xs[i.val] = key ∧ (∀ j : Fin xs.length, j.val < i.val → xs[j.val] ≠ key))`
	case "contains":
		body = `∀ (xs : List Nat) (key : Nat), xs.length < %[1]d →
    implementation xs [] key = .done (if key ∈ xs then 1 else 0)`
	case "min":
		lemmas = reductionLemma
		body = `∀ (xs : List Nat), xs.length < %[1]d →
    (xs = [] ∧ implementation xs [] 0 = .panic) ∨
    (∃ m : Nat, implementation xs [] 0 = .done (Int.ofNat m) ∧
      m ∈ xs ∧ ∀ x ∈ xs, m ≤ x)`
	case "max":
		lemmas = reductionLemma
		body = `∀ (xs : List Nat), xs.length < %[1]d →
    (xs = [] ∧ implementation xs [] 0 = .panic) ∨
    (∃ m : Nat, implementation xs [] 0 = .done (Int.ofNat m) ∧
      m ∈ xs ∧ ∀ x ∈ xs, x ≤ m)`
	default:
		return ""
	}
	return lemmas + "\ndef Contract : Prop :=\n  " + fmt.Sprintf(body, uint64(1)<<(bits-1)) + "\n"
}

// The induction proof only relies on a selector taking one of its inputs
// and bounding both. The tactics must discharge the actual model equations.
const reductionLemma = `
theorem scan_reduction (xs : List Nat) (first : 0 < xs.length)
    (combine : Nat → Nat → Nat) (rel : Nat → Nat → Prop)
    (refl : ∀ x, rel x x) (trans : ∀ x y z, rel x y → rel y z → rel x z)
    (select : ∀ a b, combine a b = a ∨ combine a b = b)
    (left : ∀ a b, rel (combine a b) a) (right : ∀ a b, rel (combine a b) b)
    (init : implementation xs [] 0 = run xs [] 0 (xs.length+1) 1 xs[0])
    (advance : ∀ (i acc : Nat) (h : i < xs.length),
      step xs [] 0 i acc = .next (i+1) (combine acc xs[i]))
    (finish : ∀ (i acc : Nat), i = xs.length → step xs [] 0 i acc = .done (Int.ofNat acc)) :
    ∃ m : Nat, implementation xs [] 0 = .done (Int.ofNat m) ∧
      m ∈ xs ∧ ∀ x ∈ xs, rel m x := by
  let bound := fun i m : Nat => ∀ j : Fin xs.length, j.val < i → rel m xs[j.val]
  have scan (fuel i acc : Nat) (le : i ≤ xs.length) (budget : xs.length - i < fuel)
      (member : acc ∈ xs) (pre : bound i acc) :
      ∃ m : Nat, run xs [] 0 fuel i acc = .done (Int.ofNat m) ∧
        m ∈ xs ∧ ∀ x ∈ xs, rel m x := by
    induction fuel generalizing i acc with
    | zero => omega
    | succ f ih =>
      rw [run]
      by_cases inside : i < xs.length
      · rw [advance i acc inside]
        apply ih (i+1) (combine acc xs[i]) (by omega) (by omega)
        · rcases select acc xs[i] with h | h
          · rw [h]; exact member
          · rw [h]; exact List.getElem_mem inside
        · intro j hj
          by_cases eq : j.val = i
          · simpa only [eq] using right acc xs[i]
          exact trans _ acc _ (left _ _) (pre j (by omega))
      · rw [finish i acc (by omega)]
        refine ⟨acc, rfl, member, ?_⟩
        intro x hx
        obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp hx
        rw [← eq]
        exact pre ⟨j, hj⟩ (by simpa using show j < i by omega)
  rw [init]
  apply scan (xs.length+1) 1 xs[0] (by omega) (by omega) (List.getElem_mem first)
  intro j hj
  have eq : j.val = 0 := by omega
  simpa only [eq] using refl xs[0]
`
