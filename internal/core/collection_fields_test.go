package core_test

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"maps"
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const fieldsFixture = "../../testdata/conformance/m47_fields"

func cells(xs []int) core.Value {
	out := core.Value{Slice: make([]uint64, len(xs))}
	for i, x := range xs {
		out.Slice[i] = uint64(x)
	}
	return out
}

func leanCells(prefix string, xs []int) string {
	return prefix + "[" + strings.Trim(strings.ReplaceAll(fmt.Sprint(xs), " ", ","), "[]") + "]"
}

// Compare compiled methods that read and replace strings, arrays and slices in
// a struct with fresh and restored IR and both Lean definitions.
func TestCollectionFields(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	type lexer struct {
		Input []int
		Pos   int
		Stack []int
		Seen  []int
	}
	type row struct {
		Name          string
		Before, After lexer
		Labels        [][]int
		Arg           int
		Out           uint64
		Panic         bool
	}
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			rows := map[string][]row{}
			for line := range strings.SplitSeq(string(runNativeFixture(t, fieldsFixture, "TestNativeFields")), "\n") {
				if data, ok := strings.CutPrefix(line, fmt.Sprintf("fields/%d ", bits)); ok {
					var r row
					if err := json.Unmarshal([]byte(data), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			word := func(n int) core.Value { return core.Value{Word: uint64(n)} }
			state := func(l lexer) (core.Value, string) {
				return core.Value{Fields: []core.Value{cells(l.Input), word(l.Pos), cells(l.Stack), cells(l.Seen)}},
					fmt.Sprintf("⟨%s,%d,%s,%s⟩", leanCells("", l.Input), l.Pos, leanCells("", l.Stack), leanCells("#v", l.Seen))
			}
			label := func(name, tag []int) (core.Value, string) {
				return core.Value{Fields: []core.Value{cells(name), cells([]int{0, 0}), cells(tag)}},
					fmt.Sprintf("⟨%s,#v[0,0],%s⟩", leanCells("", name), leanCells("#v", tag))
			}
			for name, count := range map[string]int{"Lexer.Next": 5, "Lexer.Top": 5, "Lexer.Mark": 20, "Label.Same": 8, "Label.Retag": 16} {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, fieldsFixture, ".", name)
					q, model := replayModel(t, p)
					if len(rows[name]) != count {
						t.Fatalf("%d observations", len(rows[name]))
					}
					var probes strings.Builder
					for _, r := range rows[name] {
						var args, want []core.Value
						var input, output string
						if strings.HasPrefix(name, "Label.") {
							a, leanA := label(r.Labels[0], r.Labels[1])
							b, leanB := label(r.Labels[2], r.Labels[3])
							if name == "Label.Same" {
								args, input = []core.Value{a, b}, " "+leanA+" "+leanB
								want, output = []core.Value{{Word: r.Out}}, fmt.Sprint(r.Out != 0)
							} else {
								args, input = []core.Value{a, word(r.Arg), {Word: 9}}, fmt.Sprintf(" %s (%d) 9", leanA, r.Arg)
								want, output = []core.Value{b}, "(.done "+leanB+")"
							}
						} else {
							before, lean := state(r.Before)
							after, leanAfter := state(r.After)
							args, input = []core.Value{before}, " "+lean
							want, output = []core.Value{{Word: r.Out}}, fmt.Sprintf("(.done %d)", r.Out)
							if name == "Lexer.Top" {
								if !reflect.DeepEqual(r.Before, r.After) {
									t.Fatal("Top wrote its receiver")
								}
							} else {
								want, output = append(want, after), fmt.Sprintf("(.done (%d,%s))", r.Out, leanAfter)
							}
							if name == "Lexer.Mark" {
								args, input = append(args, word(r.Arg)), fmt.Sprintf("%s (%d)", input, r.Arg)
							}
						}
						if r.Panic {
							output = ".panic"
						}
						for _, p := range []*core.Program{p, q} {
							if r.Panic {
								if got, err := core.Execute(p, args); err != nil || got.Status != core.Panicked || !errors.Is(got.Cause, core.ErrBounds) {
									t.Fatalf("%s%s: got %+v %v, want a panic", name, input, got, err)
								}
							} else if got, err := core.Eval(p, args); err != nil || !reflect.DeepEqual(got, want) {
								t.Fatalf("%s%s: got %+v %v, want %+v", name, input, got, err, want)
							}
						}
						oracleExample(&probes, input, output)
					}
					checkOracleLean(t, model, probes.String())
				})
			}
		})
	}
}

func TestCollectionFieldUses(t *testing.T) {
	const shared = "store to an array that a slice"
	for name, want := range map[string]string{
		"Buffer.Attach":  "unsupported receiver field address use",
		"Buffer.Put":     shared,
		"Buffer.PutTail": shared,
		"Buffer.Clear":   shared,
		"Buffer.SetPart": shared,
		"Label.Fill":     shared,
		"Buffer.Poke":    "store to a slice that may share an array",
		"Buffer.IsNil":   "comparison of a slice with nil",
		"Buffer.Room":    "cap(",
		"Buffer.Push":    "share an array",
		"Buffer.Overlap": "unsupported local storage or address use",
	} {
		if _, err := core.Load(fieldsFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
	for name, rules := range map[string][]string{
		"Buffer.Widen": {"slice_fields", "receiver_panic"},
		"Lexer.Reset":  {"slice_fields"},
		"Lexer.Next":   {"slice_fields", "receiver_panic"},
		"Label.Write":  {"receiver_panic"},
		"Label.Same":   nil,
	} {
		got := core.ModelAssumptions([]*core.Program{evalLoad(t, fieldsFixture, ".", name)})
		for _, rule := range []string{"slice_fields", "receiver_panic"} {
			if want := strings.Contains(strings.Join(rules, " "), rule); (got[rule] != "") != want {
				t.Errorf("%s: %s = %q", name, rule, got[rule])
			}
		}
	}
}

// Validate must reject shared memory in serialized IR, where the frontend's
// check is gone.
func TestCollectionFieldBoundary(t *testing.T) {
	for name, tc := range map[string]struct {
		load, want string
		change     func(*core.Program)
	}{
		"slice beside a written array": {"Lexer.Mark", "changes an array that a slice may share", func(p *core.Program) {
			data, err := json.Marshal(p)
			if err != nil {
				t.Fatal(err)
			}
			*p = core.Program{}
			if err := json.Unmarshal(bytes.ReplaceAll(data, []byte("[]uint8"), []byte("[]uint16")), p); err != nil {
				t.Fatal(err)
			}
		}},
		"slice in an argument": {"Lexer.Mark", "changes an array that a slice may share", func(p *core.Program) {
			const view = "record:example.org/vergo/conformance/m47.View"
			p.Records = maps.Clone(p.Records)
			p.Records[view] = core.Record{Name: "View", Fields: []core.Field{{Name: "data", Type: "[]uint16"}}}
			p.Inputs = append(p.Inputs, view)
		}},
		"unchecked read":  {"Lexer.Next", "unchecked receiver", func(p *core.Program) { p.Entry.No.Checks = nil }},
		"unchecked write": {"Lexer.Mark", "unchecked receiver", func(p *core.Program) { p.Entry.Checks = p.Entry.Checks[:1] }},
		"slice equality": {"Label.Same", "invalid comparison type", func(p *core.Program) {
			const label = "record:example.org/vergo/conformance/m47.Label"
			p.Records = maps.Clone(p.Records)
			p.Records[label] = core.Record{Name: "Label", Fields: []core.Field{{Name: "name", Type: "[]uint8"}}}
		}},
	} {
		t.Run(name, func(t *testing.T) {
			p, _ := replayModel(t, evalLoad(t, fieldsFixture, ".", tc.load))
			tc.change(p)
			if err := core.Validate(p); err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("want %q, got %v", tc.want, err)
			}
		})
	}
	// Go ignores blank fields, so the model fixes them to zero.
	p := evalLoad(t, fieldsFixture, ".", "Label.Same")
	label := func(blank ...int) core.Value {
		return core.Value{Fields: []core.Value{cells(nil), cells(blank), cells([]int{1, 2})}}
	}
	if _, err := core.Eval(p, []core.Value{label(0, 0), label(0, 0)}); err != nil {
		t.Error(err)
	}
	if _, err := core.Eval(p, []core.Value{label(0, 0), label(0, 1)}); err == nil {
		t.Error("accepted a nonzero blank array")
	}
}

// A struct can hold a slice or a map of itself. Looking for blockers must end.
func TestRecursiveStructs(t *testing.T) {
	enterProbeModule(t, `package probe
type Tree struct { Kids map[string]Tree; N int }
type List struct { Kids []List; N int }
type Left struct { Rights map[string]Right; N int }
type Right struct { Lefts []Left; N int }
type Self []Self
func TreeN(t Tree) int { return t.N }
func ListN(l List) int { return l.N }
func Copy(l List) List { return l }
func Kids(l List) int { return len(l.Kids) }
func Lefts(m map[string]Right, k string) int { return len(m[k].Lefts) }
func Selves(s Self) int { return len(s) }
`)
	report, err := core.DiscoverBlockers(".", "", ".")
	if err != nil {
		t.Fatal(err)
	}
	accepted := map[string]bool{}
	for _, s := range report.Packages[0].Symbols {
		accepted[s.Selector] = s.Blocker == nil
	}
	want := map[string]bool{"TreeN": true, "ListN": true, "Copy": false, "Kids": false, "Lefts": false, "Selves": false}
	if !maps.Equal(accepted, want) {
		t.Errorf("accepted %v, want %v", accepted, want)
	}
}
