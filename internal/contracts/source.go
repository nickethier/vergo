// Package contracts embeds the reviewed Lean propositions independently
// of the SSA frontend and renderer. Each selected source imports Model.
package contracts

import (
	"embed"
	"fmt"
	"strings"
)

//go:embed *.lean
var files embed.FS

// Target emits the contract's independent machine-int boundary. The
// model has its own indexLimit, so a width mismatch is visible to Lean.
func Target(bits int) (string, error) {
	if bits != 32 && bits != 64 {
		return "", fmt.Errorf("unsupported Go int width %d", bits)
	}
	return fmt.Sprintf(`namespace Target
def intLimit : Nat := %d
def maxInt : Nat := intLimit - 1
end Target
`, uint64(1)<<(bits-1)), nil
}

// Source returns the same reviewed proposition for every target.
func Source(kind string) (string, error) {
	switch kind {
	case "equal", "index", "contains", "min", "max", "less", "compare", "sorted", "lex", "binary", "add64", "lower-bound", "midpoint", "move", "sequence", "reverse", "reverse-range", "break-patterns", "insertion", "partial-insertion", "partition-equal", "partition", "sift-down", "heap-sort", "choose-pivot", "pdqsort", "sort",
		"less-by-key", "insertion-by-key", "partial-insertion-by-key", "partition-equal-by-key", "partition-by-key", "sift-down-by-key", "heap-sort-by-key", "pdqsort-by-key", "sort-by-key",
		"swap-range", "rotate", "insertion-stable-by-key", "sym-merge-by-key", "stable-by-key", "sort-stable-by-key":
	default:
		return "", fmt.Errorf("unsupported Lean contract %q", kind)
	}
	name := kind
	if kind == "partition" {
		// Partition.lean is the shared support module.
		name = "partition-ordered"
	}
	body, err := files.ReadFile(name + ".lean")
	if err != nil {
		return "", err
	}
	source := string(body)
	if kind == "min" || kind == "max" {
		// Both contracts expose the same proven lemma to the proof module.
		lemma, err := files.ReadFile("Reduction.lean")
		if err != nil {
			return "", err
		}
		source += "\n" + strings.TrimPrefix(string(lemma), "import Model\n\n")
	}
	return source, nil
}
