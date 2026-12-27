package core_test

import (
	"encoding/json"
	"errors"
	"fmt"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const tallyFixture = "../../testdata/conformance/m80_tally"

// Compare compiled loops that keep a struct with fresh and restored IR and both
// Lean definitions.
func TestLoopStructs(t *testing.T) {
	checkObservations(t, tallyFixture, "TestNativeTally", "tally", map[string]observed{
		"Scan":      {"text", []string{"bool"}, 9},
		"Balanced":  {"text", []string{"bool"}, 9},
		"Two":       {"text", []string{"int"}, 9},
		"Fill":      {"text", []string{"tally"}, 9},
		"Clean":     {"text", []string{"bool"}, 9},
		"Whole":     {"text", []string{"bool"}, 9},
		"First":     {"text", []string{"bool"}, 9},
		"Built":     {"int", []string{"int"}, 8},
		"Opened":    {"int", []string{"int", "bool"}, 8},
		"Countdown": {"int", []string{"int"}, 8},
		"Rows":      {"int", []string{"int"}, 8},
		"Sum":       {"list", []string{"int"}, 6},
		"Votes":     {"list", []string{"int"}, 5},
		"Number":    {"text", []string{"word", "bool"}, 6},
		"Small":     {"text", []string{"bool"}, 6},
		"Read":      {"text", []string{"word"}, 6},
		"Total":     {"text", []string{"word"}, 6},
	}, func(kind string, cells []uint64) (core.Value, string) {
		fields := []core.Value{coreWord("int", cells[:1]), coreWord("int", cells[1:2]), coreWord("bool", cells[2:])}
		return core.Value{Fields: fields}, fmt.Sprintf("⟨%s,%s,%s⟩", leanWord("int", cells[:1]), leanWord("int", cells[1:2]), leanWord("bool", cells[2:]))
	})
}

// observed describes a function in a fixture: the kinds of its input and results,
// and how many calls the compiled Go test prints.
type observed struct {
	arg     string
	results []string
	count   int
}

// hasLoop reports whether p or a function that it calls has a loop.
func hasLoop(p *core.Program) bool { return p.Step != nil || slices.ContainsFunc(p.Callees, hasLoop) }

// checkObservations compares compiled Go calls, printed by the fixture's test,
// with the evaluator and with Lean. record encodes the struct kinds. Lean does not
// see the functions named in evalOnly.
func checkObservations(t *testing.T, fixture, test, tag string, shapes map[string]observed, record func(kind string, cells []uint64) (core.Value, string), evalOnly ...string) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	type row struct {
		Name  string
		Arg   []uint64
		Out   [][]uint64
		Panic bool
	}
	encode := func(kind string, cells []uint64) (core.Value, string) {
		switch kind {
		case "text":
			return coreWord("list", cells), leanWord("list", cells)
		case "list":
			parts := make([]string, len(cells))
			for i := range cells {
				parts[i] = leanWord("int", cells[i:i+1])
			}
			return coreWord("list", cells), "[" + strings.Join(parts, ",") + "]"
		case "word", "int", "bool":
			return coreWord(kind, cells), leanWord(kind, cells)
		}
		return record(kind, cells)
	}
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			rows := map[string][]row{}
			for line := range strings.SplitSeq(string(runNativeFixture(t, fixture, test)), "\n") {
				if data, ok := strings.CutPrefix(line, fmt.Sprintf("%s/%d ", tag, bits)); ok {
					var r row
					if err := json.Unmarshal([]byte(data), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			for name, shape := range shapes {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, fixture, ".", name)
					q, model := replayModel(t, p)
					if len(rows[name]) != shape.count {
						t.Fatalf("%d observations", len(rows[name]))
					}
					fueled := hasLoop(p)
					canPanic := strings.Contains(model, "Outcome")
					var probes strings.Builder
					for _, r := range rows[name] {
						arg, input := encode(shape.arg, r.Arg)
						fuel := 12
						if len(r.Arg) > 10 {
							fuel = 3 * len(r.Arg)
						}
						output := ".panic"
						var want []core.Value
						if !r.Panic {
							var results []string
							for i, kind := range shape.results {
								v, lean := encode(kind, r.Out[i])
								want = append(want, v)
								results = append(results, lean)
							}
							output = "(.done " + strings.Join(results, " ") + ")"
							if !fueled { // The results are one tuple.
								output = "(" + strings.Join(results, ", ") + ")"
								if canPanic {
									output = "(.done " + output + ")"
								}
							}
						}
						for _, p := range []*core.Program{p, q} {
							got, err := core.ExecuteFuel(p, []core.Value{arg}, fuel)
							if err != nil {
								t.Fatalf("%s %s: %v", name, input, err)
							}
							if r.Panic {
								if got.Status != core.Panicked || !errors.Is(got.Cause, core.ErrBounds) && !errors.Is(got.Cause, core.ErrDivideByZero) {
									t.Fatalf("%s %s: got %+v, want a panic", name, input, got)
								}
								continue
							}
							if got.Status != core.Returned || !slices.EqualFunc(slices.Concat(got.Results, got.PostState), want, func(x, y core.Value) bool { return fmt.Sprint(x) == fmt.Sprint(y) }) {
								t.Fatalf("%s %s: got %+v, want %+v", name, input, got, want)
							}
						}
						if fueled {
							input += fmt.Sprintf(" %d", fuel)
						}
						if strings.Contains(model, "Vergo.Sort.") {
							// Proofs cannot compute what a sort that Vergo trusts returns. Lean can run it.
							fmt.Fprintf(&probes, "\n#guard implementation %s = %s\n#guard interpreted %s = %s\n", input, output, input, output)
							continue
						}
						oracleExample(&probes, " "+input, output)
					}
					if slices.Contains(evalOnly, name) {
						return
					}
					// The kernel alone is faster on the large words of a time.
					checkOracleLean(t, model, strings.ReplaceAll(probes.String(), "by decide\n", "by decide +kernel\n"))
				})
			}
		})
	}
}

func TestLoopStructUses(t *testing.T) {
	const unchecked = "kept in a loop where its error may be non-nil"
	for name, want := range map[string]string{
		"Ignored":   unchecked,
		"Kept":      "address of a local struct is stored",
		"Late":      unchecked,
		"Swapped":   "unsupported use of the address of a local struct",
		"Unordered": "Go does not order a field read",
	} {
		if _, err := core.LoadMemory(tallyFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
}

// Validate must reject serialized IR that loses what a visit wrote to a struct.
func TestLoopStructBoundary(t *testing.T) {
	const loses = "a loop loses a store to a local struct"
	next := func(n *core.Node) *core.Node {
		var find func(*core.Node) *core.Node
		find = func(n *core.Node) *core.Node {
			if n == nil || n.Kind == "next" {
				return n
			}
			if m := find(n.Yes); m != nil {
				return m
			}
			return find(n.No)
		}
		return find(n)
	}
	for name, tc := range map[string]struct {
		load, want string
		change     func(*core.Program)
	}{
		"visit without its write": {"Scan", loses, func(p *core.Program) {
			i := p.StructSlots[0]
			next(p.Step).Values[i] = &core.Expr{Op: "slot", Type: p.Slots[i], ID: i}
		}},
		"write not logged":  {"Scan", "call of a pointer method on something other", func(p *core.Program) { next(p.Step).ReceiverStores = nil }},
		"entry not logged":  {"Built", "a struct that a call returned has no number", func(p *core.Program) { next(p.Entry).ReceiverStores = nil }},
		"structs exchanged": {"Two", "calls a method on other contents", func(p *core.Program) { slices.Reverse(p.StructSlots) }},
		"one slot twice":    {"Two", "", func(p *core.Program) { p.StructSlots[1] = p.StructSlots[0] }},
		"number slot":       {"Scan", "", func(p *core.Program) { p.StructSlots[0] = 0 }},
		"missing slot":      {"Scan", "", func(p *core.Program) { p.StructSlots[0] = -1 }},
		"far slot":          {"Scan", "", func(p *core.Program) { p.StructSlots[0] = 9 }},
		"unmarked loop":     {"Scan", "only a writing method can call another", func(p *core.Program) { p.Version = 3 }},
		"no loop":           {"New", "", func(p *core.Program) { p.StructSlots = []int{0} }},
	} {
		p, _ := replayModel(t, evalLoad(t, tallyFixture, ".", tc.load))
		tc.change(p)
		if err := core.Validate(p); err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("%s: want %q, got %v", name, tc.want, err)
		}
	}
}
