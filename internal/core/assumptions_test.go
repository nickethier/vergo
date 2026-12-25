package core_test

import (
	"encoding/json"
	"fmt"
	"maps"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

func TestSliceAccessAssumptions(t *testing.T) {
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			roots, err := core.LoadRoots(".", "slices", []string{"Reverse", "Sort", "Equal", "Index", "Compare"})
			if err != nil {
				t.Fatal(err)
			}
			for _, p := range roots {
				if _, err := core.Render(p, "auto"); err != nil {
					t.Fatal(err)
				}
				rules := core.ModelAssumptions([]*core.Program{p})
				want, n := "stable read", 2
				switch p.Function {
				case "Reverse", "Sort":
					want, n = "exclusive access", 1
				case "Index":
					n = 1
				}
				for i := range n {
					needle := fmt.Sprintf(" arg%d requires %s.", i, want)
					if !slices.ContainsFunc(slices.Collect(maps.Values(rules)), func(s string) bool {
						return strings.HasPrefix(s, "slices."+p.Function+"[") && !strings.Contains(s, "/Callee") && strings.HasSuffix(s, needle)
					}) {
						t.Fatalf("%s missing %s in %+v", p.Function, needle, rules)
					}
				}
			}
		})
	}
}

func TestSliceFailureAssumptionsPerRoot(t *testing.T) {
	var roots []*core.Program
	for _, probe := range []struct{ pkg, name string }{{"m11_composition", "Zero"}, {"m30_mutable", "Bump"}} {
		p, err := core.Load("../../testdata/conformance/"+probe.pkg, ".", probe.name)
		if err != nil {
			t.Fatal(err)
		}
		roots = append(roots, p)
	}
	rules := core.ModelAssumptions(roots)
	slices.Reverse(roots)
	if !maps.Equal(rules, core.ModelAssumptions(roots)) {
		t.Fatal("order-dependent access rules")
	}
	for _, suffix := range []string{".Zero arg0 requires exclusive access. Bounds failure precedes mutation.", ".Bump arg0 requires exclusive access. Bounds failure retains completed writes."} {
		if !slices.ContainsFunc(slices.Collect(maps.Values(rules)), func(s string) bool { return strings.HasSuffix(s, suffix) }) {
			t.Fatalf("missing %q in %v", suffix, rules)
		}
	}
}

func TestErasedAssumptionsReplay(t *testing.T) {
	enterProbeModule(t, `package probe
import ("errors";"strconv")
func Discard(n int) bool { _ = errors.New("index " + strconv.Itoa(n)); return true }
func Caller(n int) bool { return Discard(n) }
func Plain(n int) bool { return true }
`)
	roots, err := core.LoadRoots(".", ".", []string{"Caller", "Plain"})
	if err != nil {
		t.Fatal(err)
	}
	p := roots[0]
	if _, err := core.Render(p, "auto"); err != nil {
		t.Fatal(err)
	}
	rules := core.ModelAssumptions(roots)
	for _, op := range []string{"strconv.Itoa", "errors.New", "concat"} {
		if rules["erased.example.org/probe.Caller/Callee0/example.org/probe.Discard."+op] == "" {
			t.Fatalf("lost erased operation %s in %v", op, rules)
		}
	}
	if len(core.ModelAssumptions(roots[1:])) != 0 {
		t.Fatal("attributed erased calls to plain root")
	}
	b, err := json.Marshal(p)
	if err != nil {
		t.Fatal(err)
	}
	var restored core.Program
	if err := json.Unmarshal(b, &restored); err != nil {
		t.Fatal(err)
	}
	if err := core.Validate(&restored); err != nil || !maps.Equal(rules, core.ModelAssumptions([]*core.Program{&restored})) {
		t.Fatalf("replay: %v", err)
	}
	restored.Callees[0].Erased = 1 << 15
	if core.Validate(&restored) == nil {
		t.Fatal("accepted unknown operation")
	}
}

func TestBoundaryAssumptionUnion(t *testing.T) {
	roots := []core.RenderInterface{
		{Adapter: core.UnwindAdapter}, {MapOrder: true}, {MemoryRoots: 4},
		{MemoryPair: true}, {MemoryTriple: true}, {WritableReceiver: true, Function: "T.Set"},
		{ReadOnlyReceiver: true, Function: "T.Get"}, {ReadOnlyReceiver: true, Function: "T.Size"}, {WritableReceiver: true, Function: "Fill"},
	}
	record := map[string]string{
		"unwind": core.UnwindAssumption, "map_order": core.MapOrderAssumption,
		"memory_roots": core.MemoryRootsAssumption, "memory_pair": core.MemoryPairAssumption,
		"memory_triple": core.MemoryTripleAssumption, "writable_receiver": core.WritableReceiverAssumption,
		"read_only_receiver": core.ReadOnlyReceiverAssumption,
		"borrowed_struct":    core.BorrowedStructAssumption,
		"qualified.effect":   "checked separately",
	}
	if err := core.CheckBoundaryAssumptions(roots, record); err != nil {
		t.Fatal(err)
	}
	for key := range record {
		if key == "qualified.effect" {
			continue
		}
		bad := maps.Clone(record)
		delete(bad, key)
		if core.CheckBoundaryAssumptions(roots, bad) == nil {
			t.Errorf("accepted missing %s", key)
		}
		bad[key] = "changed"
		if core.CheckBoundaryAssumptions(roots, bad) == nil {
			t.Errorf("accepted changed %s", key)
		}
		if core.CheckBoundaryAssumptions(nil, map[string]string{key: ""}) == nil {
			t.Errorf("accepted surplus %s", key)
		}
	}
}
