package core_test

import (
	"encoding/json"
	"fmt"
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const chainFixture = "../../testdata/conformance/m69_chain"

// Compare compiled chains of calls with fresh and restored IR and both Lean
// definitions.
func TestReceiverResults(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	type row struct {
		Name string
		Recv []uint64
		Args []int64
		Out  []uint64
	}
	// A name is one letter repeated, except the one that Build sets.
	name := func(n uint64) []uint64 {
		if n == 3 {
			return []uint64{97, 108, 108}
		}
		return []uint64{97, 97}[:n]
	}
	query := func(cells []uint64) (core.Value, string) {
		words := []uint64{cells[0], cells[1]}
		fields := []core.Value{coreWord("int", words[:1]), coreWord("int", words[1:]), coreWord("list", name(cells[3])), coreWord("bool", cells[2:3])}
		return core.Value{Fields: fields}, fmt.Sprintf("⟨%s,%s,%s,%s⟩", leanWord("int", words[:1]), leanWord("int", words[1:]), leanWord("list", name(cells[3])), leanWord("bool", cells[2:3]))
	}
	shapes := map[string]struct {
		result string
		self   bool
		count  int
	}{
		"Query.Limit": {"query", true, 14},
		"Query.Skip":  {"query", true, 14},
		"Query.Both":  {"query", true, 14},
		"Query.Page":  {"query", true, 98},
		"Query.Clear": {"query", false, 2},
		"Build":       {"query", false, 7},
		"Field":       {"int", false, 7},
		"Alias":       {"bool", false, 7},
		"Total":       {"int", false, 49},
	}
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			rows := map[string][]row{}
			for line := range strings.SplitSeq(string(runNativeFixture(t, chainFixture, "TestNativeChain")), "\n") {
				if data, ok := strings.CutPrefix(line, fmt.Sprintf("chain/%d ", bits)); ok {
					var r row
					if err := json.Unmarshal([]byte(data), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			for name, shape := range shapes {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, chainFixture, ".", name)
					if p.ReturnsReceiver != shape.self {
						t.Fatalf("returns receiver: %v", p.ReturnsReceiver)
					}
					q, model := replayModel(t, p)
					if len(rows[name]) != shape.count {
						t.Fatalf("%d observations", len(rows[name]))
					}
					var probes strings.Builder
					for _, r := range rows[name] {
						var args []core.Value
						input := ""
						if r.Recv != nil {
							v, lean := query(r.Recv)
							args, input = append(args, v), " "+lean
						}
						for _, a := range r.Args {
							args = append(args, coreWord("int", []uint64{uint64(a)}))
							input += " " + leanWord("int", []uint64{uint64(a)})
						}
						want, output := core.Value{}, ""
						if shape.result == "query" {
							want, output = query(r.Out)
						} else {
							want, output = coreWord(shape.result, r.Out), leanWord(shape.result, r.Out)
						}
						for _, p := range []*core.Program{p, q} {
							got, err := core.Execute(p, args)
							if err != nil || got.Status != core.Returned || !reflect.DeepEqual(append(got.Results, got.PostState...), []core.Value{want}) {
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

func TestReceiverResultUses(t *testing.T) {
	const other, unordered = "which may not be the receiver", "Go does not order a field read"
	for name, want := range map[string]string{
		"Before":      unordered,
		"Inside":      unordered,
		"Kept":        "address of a local struct is stored",
		"Query.Again": other,
		"Query.Clone": other,
		"Query.Last":  other,
		"Query.Maybe": other,
		"Query.Next":  other,
		"Query.Pair":  "result of type",
		"Query.Same":  "from a method that does not change its receiver",
		"Query.Saved": "unsupported writable receiver use",
		"Reads":       "field tags of type map[string]string is not modeled",
		"Twice":       "address of a local struct returned twice",
	} {
		if _, err := core.LoadMemory(chainFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
}

func TestReceiverResultBoundary(t *testing.T) {
	for _, name := range []string{"Query.End", "Total"} {
		p, _ := replayModel(t, evalLoad(t, chainFixture, ".", name))
		p.ReturnsReceiver = true
		if err := core.Validate(p); err == nil || !strings.Contains(err.Error(), "invalid method that returns its receiver") {
			t.Errorf("%s: got %v", name, err)
		}
	}
	for name, want := range map[string]bool{"Query.Limit": true, "Query.Clear": false, "Total": false} {
		rules := core.ModelAssumptions([]*core.Program{evalLoad(t, chainFixture, ".", name)})
		if _, got := rules[core.ReturnsReceiverAssumptionKey]; got != want {
			t.Errorf("%s: %v", name, rules)
		}
	}
}
