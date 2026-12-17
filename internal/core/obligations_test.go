package core_test

import (
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"reflect"
	"runtime"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/testutil"
)

func obligationIndex(t *testing.T, p *core.Program) map[string]core.Obligation {
	t.Helper()
	index := make(map[string]core.Obligation)
	for _, site := range core.Obligations(p) {
		loc := site.Location
		if loc.File == "" || loc.Line <= 0 || loc.Column <= 0 || loc.Origin == "" || site.ID == "" || site.Kind == "" || site.Goal == "" {
			t.Fatalf("incomplete site %+v", site)
		}
		if _, ok := index[site.ID]; ok {
			t.Fatalf("duplicate obligation ID %q", site.ID)
		}
		index[site.ID] = site
	}
	return index
}

func TestEqualObligations(t *testing.T) {
	p := evalLoad(t, ".", "slices", "Equal")
	sites := obligationIndex(t, p)
	// Both reads share a branch. The guard compares against only the
	// first slice length, leaving the second length to the invariant.
	src, err := os.ReadFile(filepath.Join(runtime.GOROOT(), "src", "slices", "slices.go"))
	if err != nil {
		t.Fatal(err)
	}
	lines := strings.Split(string(src), "\n")
	for _, tc := range []struct{ id, arg, read string }{
		{"step.yes.bounds.0", "arg0", "s1[i]"},
		{"step.yes.bounds.1", "arg1", "s2[i]"},
	} {
		o := sites[tc.id]
		loc := o.Location
		if o.Kind != "bounds" || o.Goal != "0 <= slot0 && slot0 < len("+tc.arg+")" ||
			!slices.Contains(o.Hypotheses, "(slot0 < len(arg0))") || slices.Contains(o.Hypotheses, "(slot0 < len(arg1))") {
			t.Fatalf("unexpected read context %+v", o)
		}
		if loc.File != "slices.go" || loc.Origin != "instruction" || loc.Line > len(lines) ||
			strings.Index(lines[loc.Line-1], tc.read)+3 != loc.Column {
			t.Fatalf("unexpected source for %s: %+v", tc.read, loc)
		}
	}
	for _, id := range []string{"entry.no.invariant", "step.yes.no.invariant", "step.yes.no.progress", "step.no.postcondition"} {
		if _, ok := sites[id]; !ok {
			t.Fatalf("missing %s", id)
		}
	}
	if !slices.Contains(sites["step.no.postcondition"].Hypotheses, "!((slot0 < len(arg0)))") {
		t.Fatal("exit lost negated loop guard")
	}
	if sites["step.yes.no.progress"].Location.Origin != "loop" {
		t.Fatal("synthetic back edge did not identify loop")
	}
}

func TestCalleeObligations(t *testing.T) {
	p := evalLoad(t, ".", "slices", "BinarySearch")
	sites := obligationIndex(t, p)
	var caller, callee bool
	for _, o := range sites {
		if o.Package == "slices" && o.Function == "BinarySearch" && o.Kind == "call_precondition" && strings.Contains(o.Goal, "cmp.Less(") && o.Location.File == "sort.go" {
			caller = true
		}
		if o.Package == "cmp" && o.Function == "Less" && strings.HasPrefix(o.ID, "callee.") && o.Location.File == "cmp.go" {
			callee = true
		}
	}
	if !caller || !callee {
		t.Fatalf("caller %t, callee %t", caller, callee)
	}
}

func TestObligationIDsSurviveSourceEdits(t *testing.T) {
	t.Setenv("GOWORK", "off")
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte(testutil.GoMod("example.org/sites")), 0600); err != nil {
		t.Fatal(err)
	}
	load := func(body, name string) *core.Program {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, "probe.go"), []byte("package sites\n"+body), 0600); err != nil {
			t.Fatal(err)
		}
		return evalLoad(t, dir, ".", name)
	}
	const body = `func Find(xs []uint64, k uint64) int {
	for i := range xs { if xs[i] == k { return i } }
	return -1
}
`
	p := load(body, "Find")
	q := load("// comment\n\n"+strings.ReplaceAll(body, "xs", "values"), "Find")
	r := load(strings.Replace(body, "Find", "Renamed", 1), "Renamed")
	a, err := json.Marshal(p)
	if err != nil {
		t.Fatal(err)
	}
	b, err := json.Marshal(q)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(a, b) {
		t.Fatal("position metadata leaked into IR digest input")
	}
	x, y, z := core.Obligations(p), core.Obligations(q), core.Obligations(r)
	if len(x) == 0 || len(x) != len(y) || len(y) != len(z) {
		t.Fatal("unstable inventory")
	}
	for i, o := range x {
		if o.ID != z[i].ID || o.Location.Line+2 != y[i].Location.Line {
			t.Fatalf("unstable ID or stale location %v %v %v", o, y[i], z[i])
		}
		o.Location = y[i].Location
		if !reflect.DeepEqual(o, y[i]) {
			t.Fatalf("source-only edit changed goal %v %v", o, y[i])
		}
	}
}

func TestStorageObligations(t *testing.T) {
	dir := "../../testdata/conformance/m17_storage"
	for _, tc := range []struct{ fn, kind, goal string }{
		{"Grow", "allocation", "len(arg0) <= len(arg0)"},
		{"Grow", "capacity", " + len(arg0) < 2^"},
		{"Shift", "arithmetic", "Justify (len(arg0) + 1) at int"},
		{"Spare", "bounds", "cap(arg0) <= cap(arg0)"},
		{"Pgids.Merge", "bounds", "0 < len("},
	} {
		sites := obligationIndex(t, evalLoad(t, dir, ".", tc.fn))
		found := false
		for _, site := range sites {
			if site.Kind == tc.kind && strings.Contains(site.Goal, tc.goal) && site.Location.File == "probes.go" {
				found = true
			}
		}
		if !found {
			t.Errorf("%s missing %s goal containing %q", tc.fn, tc.kind, tc.goal)
		}
	}
}

func TestUnwindObligations(t *testing.T) {
	for _, fn := range []string{"Cleanup", "Recover"} {
		sites := obligationIndex(t, evalLoad(t, unwindFixture, ".", fn))
		src, err := os.ReadFile(filepath.Join(unwindFixture, "probes.go"))
		if err != nil {
			t.Fatal(err)
		}
		lines := strings.Split(string(src), "\n")
		panicSite, returnSite := false, false
		for _, site := range sites {
			loc := site.Location
			if loc.File != "probes.go" || loc.Line > len(lines) {
				t.Fatalf("bad exit location %+v", loc)
			}
			line := strings.TrimSpace(lines[loc.Line-1])
			panicSite = panicSite || strings.HasPrefix(line, "panic(")
			returnSite = returnSite || strings.HasPrefix(line, "return ")
		}
		if !panicSite || !returnSite {
			t.Errorf("%s lost exit source %+v", fn, sites)
		}
	}
}
