package core

import (
	"fmt"
	"slices"
	"strconv"
	"strings"
)

// A lookup by position in a long table does not become a chain of tests, because
// Lean's elaborator limits how deep a term can be. The model has a list of the
// values instead. Tables that a proof follows element by element stay chains.

// longLookup returns the key of the list for e, or "" for a short lookup or one
// with other keys.
func longLookup(e *Expr) string {
	if e.Op != "lookup" || len(e.Args) <= 2*maxFixedPasses+2 || e.Args[0].Type != "int" {
		return ""
	}
	var b strings.Builder
	b.WriteString(e.Type)
	for i := 1; i+1 < len(e.Args); i += 2 {
		if e.Args[i].Value != strconv.Itoa(i/2) {
			return ""
		}
		b.WriteString(" " + e.Args[i+1].Value)
	}
	return b.String() + " else " + e.Args[len(e.Args)-1].Value
}

// lookupDefs defines a function for each long lookup of the unit.
func (v *view) lookupDefs() string {
	var defs strings.Builder
	visitExpressions(v.p, func(e *Expr) bool {
		key := longLookup(e)
		if key == "" || v.lookups[key] != "" {
			return false
		}
		if v.lookups == nil {
			v.lookups = map[string]string{}
		}
		name := fmt.Sprintf("table%d", len(v.lookups))
		v.lookups[key] = name
		// Short lists keep Lean's list syntax fast.
		var parts []string
		for values := range slices.Chunk(e.Args[1:len(e.Args)-1], 64) {
			var cells []string
			for i := 1; i < len(values); i += 2 {
				cells = append(cells, v.term(values[i]))
			}
			parts = append(parts, "["+strings.Join(cells, ", ")+"]")
		}
		t, other := v.leanType(e.Type), v.term(e.Args[len(e.Args)-1])
		fmt.Fprintf(&defs, "def %sValues : List %s :=\n  %s\n", name, par(t), strings.Join(parts, " ++\n  "))
		fmt.Fprintf(&defs, "def %s (key : Int) : %s :=\n  if key < 0 then %s else (%sValues[key.toNat]?).getD %s\n", name, t, other, name, other)
		return false
	})
	return defs.String()
}

// A constant string of longText bytes gets a name. strconv reads pairs of
// digits from one of 200 bytes, at eight indexes in each pass of a loop. The
// number of uses does not matter, because restored IR shares fewer expressions.
// A text of zeros stands for a table of larger numbers. Only its length is used.
const longText = 100

func (v *view) textDefs() string {
	var defs strings.Builder
	visitExpressions(v.p, func(e *Expr) bool {
		if e.Op != "const" || e.Type != "string" || len(e.Value) < 2*longText || strings.Trim(e.Value, "0") == "" || v.texts[e.Value] != "" {
			return false
		}
		if v.texts == nil {
			v.texts = map[string]string{}
		}
		name := fmt.Sprintf("text%d", len(v.texts))
		fmt.Fprintf(&defs, "def %s : List (BitVec 8) :=\n  %s\n", name, byteLiteral(e.Value))
		v.texts[e.Value] = name
		return false
	})
	return defs.String()
}

func (v *view) text(value string) string {
	if name := v.texts[value]; name != "" {
		return name
	}
	return byteLiteral(value)
}
