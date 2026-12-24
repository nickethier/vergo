package core_test

import (
	"encoding/hex"
	"encoding/json"
	"fmt"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const tablesFixture = "../../testdata/conformance/m56_tables"

// Compare compiled functions that read package tables or call bits and utf8
// with fresh and restored IR and both Lean definitions.
func TestTables(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	type row struct {
		Name, Text string
		In, Out    []string
		Panic      bool
	}
	shapes := map[string]struct {
		count  int
		panics bool // The model has an outcome for a panic.
	}{
		"Days":     {8, true},
		"DaysWord": {8, true},
		"Marked":   {10, false},
		"In":       {48, true},
		"Marks":    {7, true},
		"First":    {23, true},
		"Lowest":   {10, false},
		"Spin":     {100, false},
		"Mix":      {10, false},
		"Step":     {10, false},
	}
	word := func(s string) core.Value {
		if s == "true" {
			return core.Value{Word: 1}
		} else if s == "false" {
			return core.Value{}
		}
		if x, err := strconv.ParseInt(s, 10, 64); err == nil {
			return core.Value{Word: uint64(x)}
		}
		x, err := strconv.ParseUint(s, 10, 64)
		if err != nil {
			t.Fatal(err)
		}
		return core.Value{Word: x}
	}
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			rows := map[string][]row{}
			for line := range strings.SplitSeq(string(runNativeFixture(t, tablesFixture, "TestNativeTables")), "\n") {
				if data, ok := strings.CutPrefix(line, fmt.Sprintf("tables/%d ", bits)); ok {
					var r row
					if err := json.Unmarshal([]byte(data), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			for name, shape := range shapes {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, tablesFixture, ".", name)
					q, model := replayModel(t, p)
					if len(rows[name]) != shape.count || p.Bits != bits || p.Function != name {
						t.Fatalf("%s: %d bits, %d observations", p.Function, p.Bits, len(rows[name]))
					}
					var probes strings.Builder
					for _, r := range rows[name] {
						var args, want []core.Value
						var input, output string
						if name == "First" {
							text, err := hex.DecodeString(r.Text)
							if err != nil {
								t.Fatal(err)
							}
							args = []core.Value{{Slice: []uint64{}}}
							cells := []string{}
							for _, b := range text {
								args[0].Slice = append(args[0].Slice, uint64(b))
								cells = append(cells, fmt.Sprint(b))
							}
							input = " [" + strings.Join(cells, ",") + "]"
						}
						for _, s := range r.In {
							args = append(args, word(s))
							input += " (" + s + ")"
						}
						for _, s := range r.Out {
							want = append(want, word(s))
						}
						status := core.Returned
						output = "(" + strings.Join(r.Out, ",") + ")"
						if r.Panic {
							status, output = core.Panicked, ".panic"
						} else if shape.panics {
							output = "(.done " + output + ")"
						}
						run := func(p *core.Program) (core.Outcome, error) { return core.Execute(p, args) }
						if name == "Marks" {
							// One visit for each step and one to exit or to panic.
							n, _ := strconv.Atoi(r.In[0])
							fuel := min(max(n, 0), 8) + 1
							run = func(p *core.Program) (core.Outcome, error) {
								if short, err := core.ExecuteFuel(p, args, fuel-1); err != nil || short.Status != core.Exhausted {
									t.Fatalf("%s%s: got %+v %v with too little fuel", name, input, short, err)
								}
								return core.ExecuteFuel(p, args, fuel)
							}
							oracleExample(&probes, fmt.Sprintf("%s %d", input, fuel-1), ".exhausted")
							input = fmt.Sprintf("%s %d", input, fuel)
						}
						for _, p := range []*core.Program{p, q} {
							got, err := run(p)
							if err != nil || got.Status != status || !slices.EqualFunc(got.Results, want, func(a, b core.Value) bool { return a.Word == b.Word }) {
								t.Fatalf("%s%s: got %+v %v, want %+v", name, input, got, err, r)
							}
						}
						// Deciding a word-sized equation needs more depth than the default.
						for _, fn := range []string{"implementation", "interpreted"} {
							fmt.Fprintf(&probes, "\nset_option maxRecDepth 20000 in\nexample : %s%s = %s := by decide\n", fn, input, output)
						}
					}
					checkOracleLean(t, model, probes.String())
				})
			}
		})
	}
}

// A table that could change, or that holds other values, stays unsupported.
func TestTableRejections(t *testing.T) {
	for name, want := range map[string]string{
		"ReadWritten":  "written is not a known constant: Write can change it",
		"ReadReplaced": "replaced is not a known constant: Replace can change it",
		"ReadStarted":  "started is not a known constant: an init function can change it",
		"ReadPointed":  "pointed is not a known constant: element can change it",
		"ReadSliced":   "sliced is not a known constant: whole can change it",
		"ReadGeneric":  "generic is not a known constant: the method set can change it",
		"ReadCaptured": "captured is not a known constant: a function literal can change it",
		"ReadField":    "field is not a known constant: SetField can change it",
		"ReadComputed": "a package variable holds a value here that Vergo cannot read from its declaration",
		"ReadLong":     "expected a package variable with at most 128 elements, or 256 bytes or Booleans",
	} {
		if _, err := core.Load(tablesFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: got %v", name, err)
		}
	}
}

// A 64-bit index can become a small int on a 32-bit platform. Vergo must not
// read the table there, unless the index shows that it is small.
func TestTableWideIndex(t *testing.T) {
	dir := t.TempDir()
	for name, text := range map[string]string{
		"go.mod": "module example.org/probe\n\ngo 1.26\n",
		"probe.go": `package probe

var table = [4]uint8{1, 2, 3, 4}

func Unsigned(i uint64) uint8 { return table[i] }
func Signed(i int64) uint8    { return table[i] }
func Masked(i uint64) uint8   { return table[i&3] }
func Shifted(i uint64) uint8  { return table[i>>62] }
`,
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for arch, wide := range map[string]bool{"386": true, "amd64": false} {
		t.Setenv("GOARCH", arch)
		for _, name := range []string{"Unsigned", "Signed", "Masked", "Shifted"} {
			p, err := core.Load(dir, ".", name)
			if wide && (name == "Unsigned" || name == "Signed") {
				if err == nil || !strings.Contains(err.Error(), "expected an index no wider than an int") {
					t.Errorf("%s/%s: got %v", arch, name, err)
				}
				continue
			} else if err != nil {
				t.Errorf("%s/%s: %v", arch, name, err)
				continue
			}
			for _, i := range []uint64{0, 3, 4, 1<<62 + 1, 1 << 32, 1<<64 - 1} {
				want, status := uint64(0), core.Returned
				if at := map[string]uint64{"Masked": i & 3, "Shifted": i >> 62}[name]; name == "Masked" || name == "Shifted" {
					want = at + 1
				} else if i < 4 {
					want = i + 1
				} else {
					status = core.Panicked
				}
				got, err := core.Execute(p, []core.Value{{Word: i}})
				if err != nil || got.Status != status || status == core.Returned && got.Results[0].Word != want {
					t.Errorf("%s/%s(%d): got %+v %v, want %d %v", arch, name, i, got, err, want, status)
				}
			}
		}
	}
}

// Reports must name the assumption, also for a table of another package and
// after a replay. A rotation needs none.
func TestTableAssumptions(t *testing.T) {
	for name, want := range map[string]string{
		"Days":   ".Days.table",
		"In":     ".In.table",
		"Marks":  ".Marks.table",
		"First":  "unicode/utf8.decodeRuneInStringSlow.table",
		"Lowest": "math/bits.TrailingZeros64.table",
		"Mix":    "",
		"Step":   "",
		"Spin":   "",
	} {
		p := evalLoad(t, tablesFixture, ".", name)
		q, _ := replayModel(t, p)
		for _, p := range []*core.Program{p, q} {
			keys := slices.Sorted(maps.Keys(core.ModelAssumptions([]*core.Program{p})))
			keys = slices.DeleteFunc(keys, func(key string) bool { return !strings.HasPrefix(key, "erased.") })
			if want == "" && len(keys) > 0 || want != "" && (len(keys) != 1 || !strings.HasSuffix(keys[0], want)) {
				t.Errorf("%s: want one assumption %q, got %v", name, want, keys)
			}
		}
	}
}
