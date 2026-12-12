package ordered

import "fmt"

// Spec quantifies over inputs with representable lengths. Nat generalizes
// uint64 elements because these loops observe only order and equality.
func Spec(kind string, bits int) string {
	if bits != 32 && bits != 64 {
		return ""
	}
	var body string
	switch kind {
	case "sorted":
		body = `∀ xs : List Nat, xs.length < %[1]d →
    implementation xs [] = .done (if xs.Pairwise (· ≤ ·) then 1 else 0)`
	case "lex":
		body = `∀ xs ys : List Nat, xs.length < %[1]d → ys.length < %[1]d →
    implementation xs ys = .done (if xs < ys then -1 else if ys < xs then 1 else 0)`
	default:
		return ""
	}
	return "\ndef Contract : Prop :=\n  " + fmt.Sprintf(body, uint64(1)<<(bits-1)) + "\n"
}
