package core_test

import (
	"math"
	"math/rand/v2"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const formattingFixture = "../../testdata/conformance/m91_formatting"

// Compare numbers as text, trimmed texts, panics with a message and local
// arrays of bytes with compiled Go.
func TestNumberTexts(t *testing.T) {
	checkFormatting(t, map[string]int{"Itoa": 51})
}

func TestWideNumberTexts(t *testing.T) {
	checkFormatting(t, map[string]int{"Decimal": 52})
}

func TestAppendedNumbers(t *testing.T) {
	checkFormatting(t, map[string]int{"Appended": 50})
}

func TestSmallNumberTexts(t *testing.T) {
	checkFormatting(t, map[string]int{"Version": 10, "Listed": 4})
}

func TestHexadecimalTexts(t *testing.T) {
	checkFormatting(t, map[string]int{"Hex": 52})
}

func TestNumberBases(t *testing.T) {
	checkFormatting(t, map[string]int{"Base36": 26, "Binary": 14})
}

func TestTrimmedTexts(t *testing.T) {
	checkFormatting(t, map[string]int{"Unit": 26, "Folder": 26, "Sentence": 26, "Unquoted": 26})
}

func TestFormattedPanics(t *testing.T) {
	checkFormatting(t, map[string]int{"Region": 26, "Limit": 13, "Half": 13, "Code": 13, "Check": 13, "Quotient": 39})
}

func TestLocalByteArrays(t *testing.T) {
	checkFormatting(t, map[string]int{"Padded": 10, "Framed": 10, "Beyond": 30})
}

func checkFormatting(t *testing.T, counts map[string]int) {
	t.Helper()
	checkTexts(t, formattingFixture, "formatting", "TestNativeFormatting", counts)
}

// The Go release that compiles this test is the one whose source is modeled, so
// many more inputs can be compared without a separate program.
func TestFormattingAgainstGo(t *testing.T) {
	load := func(name string) func(core.Value) string {
		p := evalLoad(t, formattingFixture, ".", name)
		return func(in core.Value) string {
			t.Helper()
			out, err := core.ExecuteFuel(p, []core.Value{in}, 100)
			if err != nil || out.Status != core.Returned {
				t.Fatalf("%s(%+v): %+v %v", name, in, out, err)
			}
			text := make([]byte, len(out.Results[0].Slice))
			for i, b := range out.Results[0].Slice {
				text[i] = byte(b)
			}
			return string(text)
		}
	}
	decimal, hex, base36, binary, version := load("Decimal"), load("Hex"), load("Base36"), load("Binary"), load("Version")
	random := rand.New(rand.NewPCG(1, 2))
	same := func(in uint64, got, want string) {
		t.Helper()
		if got != want {
			t.Errorf("%d: got %q, want %q", in, got, want)
		}
	}
	for i := range 256 {
		n := random.Uint64() >> (i % 64)
		if i%2 == 1 {
			n = -n
		}
		in := core.Value{Word: n}
		same(n, decimal(in), strconv.FormatInt(int64(n), 10))
		same(n, hex(in), strconv.FormatInt(int64(n), 16))
		same(n, base36(in), strconv.FormatUint(n, 36))
		small := uint64(uint16(n))
		same(small, binary(core.Value{Word: small}), strconv.FormatUint(small, 2))
	}
	same(1<<63, decimal(core.Value{Word: 1 << 63}), strconv.FormatInt(math.MinInt64, 10))
	for n := range uint64(256) {
		same(n, version(core.Value{Word: n}), "v"+strconv.FormatUint(n, 10))
	}

	// Vergo computes the sets while it translates.
	for name, trim := range map[string]func(string) string{
		"Unit":     func(s string) string { return strings.TrimLeft(s, "0123456789") },
		"Folder":   func(s string) string { return strings.TrimRight(s, "/") },
		"Sentence": func(s string) string { return strings.TrimRight(s, ".!? ") },
		"Unquoted": func(s string) string { return strings.Trim(s, `"'`) },
	} {
		model := load(name)
		for b := range uint64(256) {
			for _, bytes := range [][]uint64{{b}, {b, 'x', b}} {
				text := make([]byte, len(bytes))
				for i, b := range bytes {
					text[i] = byte(b)
				}
				if got, want := model(core.Value{Slice: bytes}), trim(string(text)); got != want {
					t.Errorf("%s(%q) = %q, want %q", name, text, got, want)
				}
			}
		}
	}
}

// A discarded message names what Vergo assumes, and a computed text does not.
func TestFormattingAssumptions(t *testing.T) {
	for name, want := range map[string][]string{
		"Region":   {"fmt.Sprintf"},
		"Limit":    {"fmt.Errorf"},
		"Quotient": {"concat", "fmt.Sprintf", "strconv.Itoa"},
		"Check":    {"errors.New", "fmt.Sprintf"},
		"Itoa":     nil,
		"Unit":     nil,
	} {
		p := evalLoad(t, formattingFixture, ".", name)
		q, _ := replayModel(t, p)
		for _, p := range []*core.Program{p, q} {
			var got []string
			for key := range core.ModelAssumptions([]*core.Program{p}) {
				// Other functions of the call are below Callee0.
				if rest, ok := strings.CutPrefix(key, "erased."+p.Package+"."+name+"."); ok {
					got = append(got, rest)
				}
			}
			slices.Sort(got)
			if !slices.Equal(got, want) {
				t.Errorf("%s: got %q, want %q", name, got, want)
			}
		}
	}
}
