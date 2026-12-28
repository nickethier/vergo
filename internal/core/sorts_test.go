package core_test

import (
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const sortingFixture = "../../testdata/conformance/m104_sorting"

// Compare compiled functions that sort with fresh and restored IR and Lean. For
// sorts that can move ties, the functions return only what the order decides.
func TestSorts(t *testing.T) {
	const inputs = 10
	numbers := observed{"text", []string{"list"}, inputs}
	text := observed{"text", []string{"text"}, inputs}
	checkObservations(t, sortingFixture, "TestNativeSorting", "sorting", map[string]observed{
		"Letters": text, "Words": text,
		"Numbers": numbers, "Ranked": numbers, "Lowest": numbers, "Ties": numbers, "Board": numbers, "Near": numbers,
	}, nil)
}

func TestSortUses(t *testing.T) {
	t.Setenv("GOWORK", "off")
	for name, want := range map[string]string{
		"ByCompare": "missing SSA body",
		"Caller":    "store to a slice that something else may reach",
		"Changing":  "a comparison that changes an element or takes its address",
		"Floats":    "elements of type float64 have no order in the model",
		"Other":     "a comparison that uses i for something other than an element of the slice that it sorts",
		"Part":      "slices.Sort of a slice that is not a variable or a field",
		"Reversed":  "sort.Reverse",
		"Shared":    "use of elements that an earlier append or store may have overwritten",
		"Shares":    "sort.Slice: a comparison that can panic",
	} {
		if _, err := core.Load(sortingFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
}

// A sort can change what a pointer to an element points to.
func TestSortUnderPointer(t *testing.T) {
	t.Setenv("GOWORK", "off")
	const found = "../hunt/testdata/found"
	for _, name := range []string{"SortedFunc", "SortedStableFunc", "SortedNumbers", "SortedInts", "SortedHeld"} {
		if _, err := core.Load(found, ".", name); err == nil || !strings.Contains(err.Error(), "write to a list whose elements have pointers") {
			t.Errorf("%s: got %v", name, err)
		}
	}
	if _, err := core.Load(found, ".", "SortedOther"); err != nil {
		t.Errorf("a sort of a list with other elements: %v", err)
	}
}

// Validate must reject serialized IR in which a sort does more than a sort may.
func TestSortBoundary(t *testing.T) {
	t.Setenv("GOWORK", "off")
	find := func(p *core.Program) (*core.Program, *core.Expr) {
		var find func(p *core.Program) (*core.Program, *core.Expr)
		find = func(p *core.Program) (*core.Program, *core.Expr) {
			if p.Entry != nil && len(p.Entry.Values) == 1 && p.Entry.Values[0].Op == "sort" {
				return p, p.Entry.Values[0]
			}
			for _, q := range p.Callees {
				if q, e := find(q); e != nil {
					return q, e
				}
			}
			return nil, nil
		}
		return find(p)
	}
	for name, tc := range map[string]struct {
		load   string
		change func(*core.Program, *core.Expr)
	}{
		"unknown sort":           {"SortInts", func(_ *core.Program, e *core.Expr) { e.Value = "sort.Stable" }},
		"another sort":           {"SortInts", func(_ *core.Program, e *core.Expr) { e.Value = "sort.Slice" }},
		"no list":                {"SortInts", func(_ *core.Program, e *core.Expr) { e.Args = nil }},
		"comparison left out":    {"Ranking", func(_ *core.Program, e *core.Expr) { e.Args = e.Args[:1] }},
		"no such comparison":     {"Ranking", func(_ *core.Program, e *core.Expr) { e.ID = 4 }},
		"one element twice":      {"Ranking", func(_ *core.Program, e *core.Expr) { e.Args[2] = e.Args[1] }},
		"elements exchanged":     {"Ranking", func(_ *core.Program, e *core.Expr) { e.Args[1], e.Args[2] = e.Args[2], e.Args[1] }},
		"comparison of numbers":  {"Ranking", func(_ *core.Program, e *core.Expr) { e.Value = "slices.SortFunc" }},
		"comparison of booleans": {"Settled", func(_ *core.Program, e *core.Expr) { e.Value = "sort.SliceStable" }},
		"list as an element":     {"Ranking", func(_ *core.Program, e *core.Expr) { e.Args[1] = e.Args[0] }},
		"recursive comparison":   {"Ranking", func(p *core.Program, e *core.Expr) { p.Callees[e.ID].Recursive = true }},
		"writing comparison":     {"Ranking", func(p *core.Program, e *core.Expr) { p.Callees[e.ID].Writable = true }},
	} {
		p, err := core.Load(sortingFixture, ".", tc.load)
		if err != nil {
			t.Fatal(err)
		}
		p, _ = replayModel(t, p)
		q, e := find(p)
		if e == nil {
			t.Fatalf("%s: no sort in %s", name, tc.load)
		}
		tc.change(q, e)
		if _, err := core.Render(p, "auto"); err == nil {
			t.Errorf("accepted: %s", name)
		}
	}
}
