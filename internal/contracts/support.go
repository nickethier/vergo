package contracts

import (
	_ "embed"
	"strings"
)

// Support exposes only standalone lemma modules. Each becomes a separate
// hashed input to the project, including in an agent's obligations packet.
func Support(name string) (string, bool) {
	switch name {
	case "Trace", "InsertionStep", "PartialStep", "InsertionFuel", "Partition", "Ordinary", "WordArithmetic", "IPv6Mask", "CIDR", "Heap", "BitsLen", "PdqSortLemmas", "UnicodeScalar", "FloatWhole", "FloatStep", "SortKey", "StableSort":
		src, err := files.ReadFile(name + ".lean")
		return string(src), err == nil
	case "DecimalText":
		// It has the digits in its own namespace, because a model can have them too.
		src, err := files.ReadFile(name + ".lean")
		digits := strings.NewReplacer("namespace Vergo", "namespace "+name, "end Vergo", "end "+name).Replace(Decimal())
		return digits + "\n" + string(src), err == nil
	case "PaddedText":
		return strings.NewReplacer("namespace Vergo", "namespace "+name, "end Vergo", "end "+name).Replace(Decimal() + "\n" + Padded()), true
	}
	return "", false
}

//go:embed Decimal.lean
var decimal string

// Decimal defines the digits of a number. Models of formatted texts contain it.
func Decimal() string { return decimal }

//go:embed Padded.lean
var padded string

// Padded defines the text of a number with a width. It needs Decimal.
func Padded() string { return padded }
