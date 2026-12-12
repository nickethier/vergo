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

// Source returns the complete Contract module for one specialization.
// Length bounds are given for a 64-bit Go int in the source files. Only the
// representability bound changes on 32-bit targets. In particular, Add64
// still works with 64-bit words. Never derive this bound from the model.
func Source(kind string, bits int) (string, error) {
	if bits != 32 && bits != 64 {
		return "", fmt.Errorf("unsupported Go int width %d", bits)
	}
	switch kind {
	case "equal", "index", "contains", "min", "max", "less", "compare", "sorted", "lex", "binary", "add64", "lower-bound", "midpoint":
	default:
		return "", fmt.Errorf("unsupported Lean contract %q", kind)
	}
	body, err := files.ReadFile(kind + ".lean")
	if err != nil {
		return "", err
	}
	source := string(body)
	if bits == 32 {
		source = strings.ReplaceAll(source, "< 9223372036854775808", "< 2147483648")
	}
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
