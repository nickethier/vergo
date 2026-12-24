package core_test

import (
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const staticFixture = "../../testdata/conformance/m81_tables"

// Compare compiled functions that pass on package tables with fresh and
// restored IR and both Lean definitions.
func TestStaticData(t *testing.T) {
	checkTexts(t, staticFixture, "tables", "TestNativeTables", map[string]int{
		"Space": 26, "Clean": 11, "Blank": 11, "Setting": 8, "Parcel": 12, "Either": 24, "Position": 12, "Label": 12,
		"Same": 48, "Step": 9, "Lower": 13, "Upper": 13, "Limit": 10, "Unchecked": 5, "Costly": 5, "Region": 5,
	})
}

func TestStaticDataRejections(t *testing.T) {
	const fixed = " is not a known constant: "
	for name, want := range map[string]string{
		"ReadElement":  "element" + fixed + "Element can change it",
		"ReadField":    "field" + fixed + "setField can change it",
		"ReadPointer":  "pointer" + fixed + "Pointer can change it",
		"ReadAppend":   "appended" + fixed + "Append can change it",
		"ReadCopy":     "copied" + fixed + "Copy can change it",
		"ReadReturn":   "returned" + fixed + "Return can change it",
		"ReadWrap":     "wrapped" + fixed + "Wrap can change it",
		"ReadPrint":    "printed" + fixed + "Print can change it",
		"ReadGeneric":  "generic" + fixed + "Generic can change it",
		"ReadCallback": "called" + fixed + "Callback can change it",
		"ReadRange":    "ranged" + fixed + "Range can change it",
		"ReadConvert":  "converted" + fixed + "Convert can change it",
		"ReadLate":     "late" + fixed + "an init function can change it",
		"ReadNumbers":  "numbers" + fixed + "it leads to a type whose writes Vergo cannot find",
		"ReadMade":     "unresolved argument",
		"Chosen":       "unresolved phi",
		"Changed":      "unsupported SSA instruction",
		"ReadRaised":   "seats" + fixed + "Raise can change it",
		"ReadRenamed":  "names" + fixed + "Rename can change it",
		"TwoTables":    "may not point to a new struct",
		"Compare":      "comparison of a pointer into a package table with another pointer",
		"Merged":       "unresolved",
		"Passed":       "may not point to a new struct",
		"Kind":         "expected a direct collection access",
	} {
		if _, err := core.Load(staticFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: got %v", name, err)
		}
	}
}

// A report names a table that only a callee reads.
func TestStaticDataAssumptions(t *testing.T) {
	for name, want := range map[string][]string{
		"Clean":  {"strings.asciiSpace", "unicode.White_Space", "unicode/utf8.acceptRanges", "unicode/utf8.first"},
		"Parcel": {"example.org/vergo/conformance/m81.standard"},
	} {
		if got := evalLoad(t, staticFixture, ".", name).PackageVariables(); !slices.Equal(got, want) {
			t.Errorf("%s: got %v, want %v", name, got, want)
		}
	}
}
