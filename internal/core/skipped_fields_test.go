package core_test

import (
	"encoding/json"
	"fmt"
	"maps"
	"reflect"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const skippedFixture = "../../testdata/conformance/m46_receivers"

const (
	cacheRule   = "skipped_fields.example.org/vergo/conformance/m46.Cache"
	versionRule = "skipped_fields.example.org/vergo/conformance/m46.Version"
)

// Compare native methods, which run with zero, unrelated and self-referential
// skipped fields, with fresh and restored IR and both Lean definitions.
func TestSkippedFields(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	type row struct {
		Name      string
		In, State []uint64
		Out       uint64
	}
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			rows := map[string][]row{}
			for line := range strings.SplitSeq(string(runNativeFixture(t, skippedFixture, "TestNativeReceivers")), "\n") {
				if data, ok := strings.CutPrefix(line, fmt.Sprintf("receivers/%d ", bits)); ok {
					var r row
					if err := json.Unmarshal([]byte(data), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			cache := func(w []uint64) (core.Value, string) {
				return core.Value{Fields: []core.Value{{Word: w[0]}, {Word: w[1]}, fields(w[2], w[3])}}, fmt.Sprintf("⟨%d,%d,⟨%d,%d⟩⟩", w[0], w[1], w[2], w[3])
			}
			for name, count := range map[string]int{"Cache.Remaining": 8, "Cache.Full": 8, "Cache.Take": 8, "Version.Newer": 6} {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, skippedFixture, ".", name)
					q, model := replayModel(t, p)
					if len(rows[name]) != count {
						t.Fatalf("%d observations", len(rows[name]))
					}
					rule, listed := cacheRule, "lock (chan struct{}), next (*example.org/vergo/conformance/m46.Cache), onEvict (func(uint64)), watch (*uint64), entries (map[string]uint64)."
					if name == "Version.Newer" {
						rule, listed = versionRule, "pre ([1]string), original (*string)."
					}
					if got := core.ModelAssumptions([]*core.Program{q})[rule]; !strings.Contains(got, listed) {
						t.Fatalf("assumption %q does not list %q", got, listed)
					}
					var probes strings.Builder
					for _, r := range rows[name] {
						var args, want []core.Value
						var input string
						output := fmt.Sprint(r.Out)
						if name != "Cache.Remaining" {
							output = fmt.Sprint(r.Out != 0)
						}
						want = []core.Value{{Word: r.Out}}
						if name == "Version.Newer" {
							args = []core.Value{fields(r.In[:2]...), fields(r.In[2:]...)}
							input = fmt.Sprintf(" ⟨%d,%d⟩ ⟨%d,%d⟩", r.In[0], r.In[1], r.In[2], r.In[3])
						} else {
							c, lean := cache(r.In)
							args, input = []core.Value{c}, " "+lean
							if name == "Cache.Take" {
								args = append(args, core.Value{Word: r.In[4]})
								input += fmt.Sprintf(" %d", r.In[4])
								post, lean := cache(r.State)
								want = append(want, post)
								output = fmt.Sprintf("(%s,%s)", output, lean)
							} else if !slices.Equal(r.State, r.In[:4]) {
								t.Fatalf("%s wrote its receiver", name)
							}
						}
						for _, p := range []*core.Program{p, q} {
							if got, err := core.Eval(p, args); err != nil || !reflect.DeepEqual(got, want) {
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

// Each message names the field, or the struct that would carry it out.
func TestSkippedFieldUses(t *testing.T) {
	for name, want := range map[string]string{
		"Cache.Last":        "field next of type *",
		"Cache.Logged":      "field log of type [][]string",
		"Cache.Nested":      "Cache).Last: field next of type *",
		"Cache.Unlink":      "field next of type *",
		"Cache.Watch":       "field watch of type *uint64",
		"Cache.Evict":       "field onEvict of type func(uint64)",
		"Cache.Unlock":      "field lock of type chan struct{}",
		"Cache.Addr":        "field watch of type *uint64",
		"Cache.Clear":       "assignment of",
		"Cache.ClearStats":  "assignment of",
		"Version.Pre":       "field pre of type [1]string",
		"Version.Bump":      "result of type",
		"Version.Same":      "comparison of",
		"Version.Boxed":     "conversion to an interface of",
		"Version.Indirect":  "field pre of type [1]string",
		"Version.Converted": "conversion of",
	} {
		if _, err := core.Load(skippedFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
}

// Validate must reject the same uses in serialized IR, where the Go source and
// the frontend's checks are gone.
func TestSkippedFieldBoundary(t *testing.T) {
	const cache, stats, version = "record:example.org/vergo/conformance/m46.Cache", "record:example.org/vergo/conformance/m46.Stats", "record:example.org/vergo/conformance/m46.Version"
	arg := func(typ string, id int) *core.Expr { return &core.Expr{Op: "arg", Type: typ, ID: id} }
	skip := func(p *core.Program, id string, change func(*core.Record)) {
		r := p.Records[id]
		r.Skipped = slices.Clone(r.Skipped)
		change(&r)
		p.Records = maps.Clone(p.Records)
		p.Records[id] = r
	}
	for name, tc := range map[string]struct {
		load, want string
		change     func(*core.Program)
	}{
		"comparison": {"Version.minor", "invalid comparison type", func(p *core.Program) {
			p.Results = []string{"bool"}
			p.Entry.Values = []*core.Expr{{Op: "==", Type: "bool", Args: []*core.Expr{arg(version, 0), arg(version, 0)}}}
		}},
		"result": {"Version.minor", "result has fields", func(p *core.Program) {
			p.Results = []string{version}
			p.Entry.Values = []*core.Expr{arg(version, 0)}
		}},
		"whole store": {"Cache.Reset", "store 0 has fields", func(p *core.Program) {
			value := &core.Expr{Op: "field", Type: stats, ID: 2, Args: []*core.Expr{arg(cache, 0)}}
			p.ReceiverStores[0] = core.ReceiverStore{Field: 2, Value: value}
		}},
		"access by Go index": {"Version.minor", "invalid field index", func(p *core.Program) { p.Entry.Values[0].ID = 2 }},
		"other argument": {"Version.minor", "only the receiver", func(p *core.Program) {
			p.Inputs = []string{"uint64", version}
			replaceExpr(p, func(e *core.Expr) bool { return e.Op == "arg" }, func(e *core.Expr) { e.ID = 1 })
		}},
		"index out of range":   {"Version.minor", "invalid skipped field", func(p *core.Program) { skip(p, version, func(r *core.Record) { r.Skipped[1].Index = 4 }) }},
		"repeated index":       {"Version.minor", "invalid skipped field", func(p *core.Program) { skip(p, version, func(r *core.Record) { r.Skipped[1].Index = 2 }) }},
		"name of a real field": {"Version.minor", "invalid skipped field", func(p *core.Program) { skip(p, version, func(r *core.Record) { r.Skipped[0].Name = "Major" }) }},
		"callee forgets": {"Version.Newer", "inconsistent record schema", func(p *core.Program) {
			skip(p.Callees[0], version, func(r *core.Record) { r.Skipped = nil })
		}},
	} {
		t.Run(name, func(t *testing.T) {
			p, _ := replayModel(t, evalLoad(t, skippedFixture, ".", tc.load))
			tc.change(p)
			if err := core.Validate(p); err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("want %q, got %v", tc.want, err)
			}
		})
	}
}

// A receipt states the skipped fields twice, in its interface and in its
// assumptions. Neither can change alone.
func TestSkippedFieldEvidence(t *testing.T) {
	p := evalLoad(t, skippedFixture, ".", "Cache.Remaining")
	_, abi, err := core.RenderWithInterface(p, "auto")
	if err != nil {
		t.Fatal(err)
	}
	roots := []core.RenderInterface{abi}
	rules := core.ModelAssumptions([]*core.Program{p})
	if err := core.CheckBoundaryAssumptions(roots, rules); err != nil {
		t.Fatal(err)
	}
	missing := maps.Clone(rules)
	delete(missing, cacheRule)
	edited := maps.Clone(rules)
	edited[cacheRule] = strings.Replace(edited[cacheRule], "next", "prev", 1)
	surplus := maps.Clone(rules)
	surplus[versionRule] = "extra"
	for name, bad := range map[string]map[string]string{"missing": missing, "edited": edited, "surplus": surplus} {
		if core.CheckBoundaryAssumptions(roots, bad) == nil {
			t.Errorf("accepted %s rule", name)
		}
	}
	roots[0].Binders[0].Value.Skipped = nil
	if core.CheckBoundaryAssumptions(roots, rules) == nil {
		t.Error("accepted an interface without the skipped fields")
	}
}
