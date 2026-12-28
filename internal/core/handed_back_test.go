package core_test

import (
	"maps"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const parserFixture = "../../testdata/conformance/m126_parsers"

// Reports name what Vergo assumes about Go's library, and only where a function
// needs it.
func TestParserAssumptions(t *testing.T) {
	for name, want := range map[string]string{
		"Head":    ".io.LimitedReader",
		"Join":    "",
		"Read":    ".binary.Read",
		"Records": "",
		"Size":    "",
		"Sum":     "",
		"Swapped": "",
	} {
		p := evalLoad(t, parserFixture, ".", name)
		q, _ := replayModel(t, p)
		for _, p := range []*core.Program{p, q} {
			var found []string
			for _, key := range slices.Sorted(maps.Keys(core.ModelAssumptions([]*core.Program{p}))) {
				for _, suffix := range []string{".io.LimitedReader", ".binary.Read", ".io.ReadAll", ".printing"} {
					if strings.HasPrefix(key, "erased.") && strings.HasSuffix(key, suffix) {
						found = append(found, suffix)
					}
				}
			}
			if got := strings.Join(slices.Compact(found), " "); got != want {
				t.Errorf("%s: got assumptions %q, want %q", name, got, want)
			}
		}
	}
}

// The model runs on both word sizes and gives what Go gives.
func TestParserResults(t *testing.T) {
	data := core.Value{Slice: []uint64{1, 2, 3, 4, 5}}
	for _, arch := range []string{"386", "amd64"} {
		t.Setenv("GOARCH", arch)
		for name, want := range map[string]uint64{"Size": 0x01020304, "Sum": 3} {
			p := evalLoad(t, parserFixture, ".", name)
			q, _ := replayModel(t, p)
			for _, p := range []*core.Program{p, q} {
				got, err := core.ExecuteFuel(p, []core.Value{data}, 9)
				if err != nil || got.Status != core.Returned || got.Results[0].Word != want {
					t.Errorf("%s %s: got %+v and error %v, want %d", arch, name, got, err, want)
				}
			}
		}
	}
}

// Each of these would need a second name for something that a call changes.
func TestParserAliases(t *testing.T) {
	for _, name := range []string{"Al1", "Al4", "Al5", "Al6", "Al8", "Al10", "Al14", "Al17", "Al21", "Al22"} {
		if _, err := core.Load("../hunt/testdata/aliases", ".", name); err == nil {
			t.Errorf("Vergo accepts %s", name)
		}
	}
}
