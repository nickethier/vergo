package core_test

import (
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

// The six orders of keys 1, 2 and 3 encoded in base 4, lexicographically.
var threeKeyOrders = []uint64{27, 30, 39, 45, 54, 57}

// Witness values past the last order select the last order.
var orderWitnesses = []uint64{0, 1, 2, 3, 4, 5, 6, 255}

func clampOrder(w uint64) uint64 { return min(w, 5) }

func evalWord(t *testing.T, p *core.Program, args ...uint64) uint64 {
	t.Helper()
	values := make([]core.Value, len(args))
	for i, a := range args {
		values[i] = core.Value{Word: a}
	}
	got, err := core.Eval(p, values)
	if err != nil || len(got) != 1 {
		t.Fatalf("%s%v: %v %v", p.Function, args, got, err)
	}
	return got[0].Word
}

func TestStableOrders(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for arch, bits := range map[string]int{"amd64": 64, "386": 32} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			data := runNativeFixture(t, stableRangeFixture, "TestNativeRange")
			type unit struct {
				programs [2]*core.Program
				model    string
				probes   strings.Builder
			}
			units := map[string]*unit{}
			for name, traversals := range map[string]int{"Sum3": 1, "Order": 1, "Twice": 2} {
				p := evalLoad(t, stableRangeFixture, ".", name)
				q, model := replayModel(t, p)
				rules := core.ModelAssumptions([]*core.Program{q})
				if p.Bits != bits || !q.MapOrder || q.MapTraversals != traversals || q.MapKeys != 3 || q.MapOrders() != 6 ||
					rules[core.MapOrdersKey] != core.MapOrdersAssumption || rules[core.MapOrderKey] != "" {
					t.Fatalf("%s: wrong order domain %+v %v", name, q, rules)
				}
				for _, typ := range q.Inputs[len(q.Inputs)-traversals:] {
					if typ != "uint8" {
						t.Fatalf("%s: witness type %s", name, typ)
					}
				}
				units[name] = &unit{programs: [2]*core.Program{p, q}, model: model}
			}
			count := 0
			sawOrder, sawTwice := map[uint64]bool{}, map[bool]bool{}
			for line := range strings.SplitSeq(string(data), "\n") {
				raw, ok := strings.CutPrefix(line, fmt.Sprintf("orders/%d ", bits))
				if !ok {
					continue
				}
				count++
				var a, b, c, sum, order uint64
				var twice bool
				if _, err := fmt.Sscan(raw, &a, &b, &c, &sum, &order, &twice); err != nil {
					t.Fatal(err)
				}
				if !slices.Contains(threeKeyOrders, order) {
					t.Fatalf("native order %d is not a permutation", order)
				}
				sawOrder[order], sawTwice[twice] = true, true
				for _, w := range orderWitnesses {
					for _, p := range units["Sum3"].programs {
						if got := evalWord(t, p, a, b, c, w); got != sum {
							t.Fatalf("Sum3 %d %d %d %d: %d, native %d", a, b, c, w, got, sum)
						}
					}
					oracleExample(&units["Sum3"].probes, fmt.Sprintf("%d %d %d %d", a, b, c, w), fmt.Sprint(sum))
				}
			}
			if count != 5 {
				t.Fatalf("observations: %d", count)
			}
			// Native need only agree with one possible order. Independently
			// check that the model realizes every order on a fixed runtime.
			realized := map[uint64]bool{}
			for _, w := range orderWitnesses {
				want := threeKeyOrders[clampOrder(w)]
				for _, p := range units["Order"].programs {
					if got := evalWord(t, p, w); got != want {
						t.Fatalf("Order %d: %d, want %d", w, got, want)
					}
				}
				realized[want] = true
				oracleExample(&units["Order"].probes, fmt.Sprint(w), fmt.Sprint(want))
			}
			if len(realized) != 6 {
				t.Fatalf("realized %d orders", len(realized))
			}
			for order := range sawOrder {
				if !realized[order] {
					t.Fatalf("native order %d not modeled", order)
				}
			}
			// The first key of order i is i/2+1, so traversals agree exactly
			// when their witnesses select orders with the same first key.
			agree := map[bool]bool{}
			for _, x := range orderWitnesses {
				for _, y := range orderWitnesses {
					want := clampOrder(x)/2 == clampOrder(y)/2
					for _, p := range units["Twice"].programs {
						if got := evalWord(t, p, x, y); got != bitWord(want) {
							t.Fatalf("Twice %d %d: %d", x, y, got)
						}
					}
					agree[want] = true
					oracleExample(&units["Twice"].probes, fmt.Sprintf("%d %d", x, y), fmt.Sprint(want))
				}
			}
			for twice := range sawTwice {
				if !agree[twice] {
					t.Fatalf("native Twice %t not modeled", twice)
				}
			}
			if len(agree) != 2 {
				t.Fatal("independent traversals must both agree and differ")
			}
			for name, u := range units {
				t.Run(name, func(t *testing.T) { checkOracleLean(t, u.model, u.probes.String()) })
			}
		})
	}
}

func restoreProgram(t *testing.T, p *core.Program) *core.Program {
	t.Helper()
	data, err := json.Marshal(p)
	if err != nil {
		t.Fatal(err)
	}
	var q core.Program
	if err := json.Unmarshal(data, &q); err != nil {
		t.Fatal(err)
	}
	return &q
}

func mapExprs(n *core.Node, f func(*core.Expr)) {
	if n == nil {
		return
	}
	var visit func(*core.Expr)
	visit = func(e *core.Expr) {
		if e == nil {
			return
		}
		f(e)
		for _, a := range e.Args {
			visit(a)
		}
	}
	visit(n.Cond)
	for _, e := range n.Values {
		visit(e)
	}
	mapExprs(n.Yes, f)
	mapExprs(n.No, f)
}

// committedProof appends a fixture contract and proof to a model.
func committedProof(t *testing.T, model, name string) string {
	t.Helper()
	var out strings.Builder
	out.WriteString(model)
	for _, file := range []string{name + ".lean", name + "Proof.lean"} {
		data, err := os.ReadFile(stableRangeFixture + "/verify/" + file)
		if err != nil {
			t.Fatal(err)
		}
		body, ok := strings.CutPrefix(string(data), "import Model\n")
		if !ok {
			body, ok = strings.CutPrefix(string(data), "import Contract\n")
		}
		if !ok {
			t.Fatalf("%s: unexpected import", file)
		}
		out.WriteString("\n" + body)
	}
	out.WriteString("\ntheorem checked : Contract := proved\n#print axioms checked\n")
	return out.String()
}

// checkProof distinguishes a rejected proof from an unexpected audit.
func checkProof(t *testing.T, source string) error {
	t.Helper()
	_, out, err := check.Run(source)
	if err != nil && !strings.Contains(err.Error(), "Lean module Audit failed") {
		t.Fatalf("unexpected Lean failure: %v %.800s", err, out)
	}
	return err
}

// A witness belongs to one traversal and only selects among its orders.
// Mutants that reuse a choice, fix the first key, or leak a witness into a
// value either fail validation or fail the committed proofs.
func TestStableOrderMutants(t *testing.T) {
	twice := evalLoad(t, stableRangeFixture, ".", "Twice")
	order := evalLoad(t, stableRangeFixture, ".", "Order")
	first := len(twice.Inputs) - twice.MapTraversals

	reused := restoreProgram(t, twice)
	mapExprs(reused.Entry, func(e *core.Expr) {
		if e.Op == "arg" && e.ID == first+1 {
			e.ID = first
		}
	})
	if err := core.Validate(reused); err != nil {
		t.Fatalf("reused choice is well formed IR: %v", err)
	}
	if evalWord(t, twice, 0, 5) != 0 || evalWord(t, reused, 0, 5) != 1 {
		t.Fatal("reused choice must agree where independent choices differ")
	}

	for name, mutate := range map[string]func(*core.Program){
		"leaked witness": func(p *core.Program) {
			p.Entry.Yes.Values = []*core.Expr{{Op: "arg", Type: "uint8", ID: first}}
		},
		"missing traversal count": func(p *core.Program) { p.MapTraversals = 0 },
		"extra traversal":         func(p *core.Program) { p.MapTraversals = 3 },
		"wrong key count":         func(p *core.Program) { p.MapKeys = 2 },
		"too many keys":           func(p *core.Program) { p.MapKeys = 5 },
		"Boolean witness":         func(p *core.Program) { p.Inputs[first] = "bool" },
		"last order compared": func(p *core.Program) {
			p.Entry.Cond.Args[1].Value = "5"
		},
		"caller input selects": func(p *core.Program) {
			p.Inputs = append([]string{"uint8"}, p.Inputs...)
			p.Entry.Cond.Args[0].ID = 0
		},
		"stripped marker": func(p *core.Program) { p.MapOrder = false },
	} {
		q := restoreProgram(t, twice)
		mutate(q)
		if core.Validate(q) == nil {
			t.Errorf("accepted %s", name)
		}
	}

	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	model := func(p *core.Program) string {
		m, err := core.Render(p, "auto")
		if err != nil {
			t.Fatal(err)
		}
		return m
	}
	t.Run("proofs", func(t *testing.T) {
		for _, name := range []string{"Sum3", "Order", "Twice"} {
			if err := checkProof(t, committedProof(t, model(evalLoad(t, stableRangeFixture, ".", name)), name)); err != nil {
				t.Fatalf("%s: %v", name, err)
			}
		}
	})
	t.Run("reused choice", func(t *testing.T) {
		if checkProof(t, committedProof(t, model(reused), "Twice")) == nil {
			t.Fatal("Twice proof accepted a reused choice")
		}
	})
	// Replace only the executable definition. The fixed first key ignores
	// the witness entirely, as a runtime with one deterministic order would.
	t.Run("fixed first key", func(t *testing.T) {
		m := model(order)
		cut := strings.LastIndex(m, "-- Agreement certificate")
		start := strings.Index(m, "def implementation (x : Nat) : Nat :=\n")
		if cut < 0 || start < 0 || start > cut {
			t.Fatal("unexpected Order model layout")
		}
		fixed := m[:start] + "def implementation (_ : Nat) : Nat := 27\n"
		if checkProof(t, committedProof(t, fixed, "Order")) == nil {
			t.Fatal("Order proof accepted a fixed first key")
		}
	})
}

func TestStableOrderBounds(t *testing.T) {
	enterProbeModule(t, `package probe
func Inner() uint8 {
	m := map[uint8]uint8{1: 0, 2: 0}
	var s uint8
	for range m {
		for j := range m {
			s = s*4 + j
			break
		}
	}
	return s
}
func Bools() bool {
	m := map[bool]uint8{false: 0, true: 1}
	var a, b bool
	for k := range m { a = k; break }
	for k := range m { b = k; break }
	return a == b
}
func Branch(a uint8) uint8 {
	m := map[uint8]uint8{4: a, 7: 1, 9: 2}
	for k, v := range m {
		if k == 7 { return v }
	}
	return 0
}
func Between() uint8 {
	m := map[uint8]uint8{1: 1, 2: 2, 3: 3}
	var t uint8
	for k := range m { t = k; break }
	m[t] = 0
	for _, v := range m { t += v }
	return t
}
func Five() uint8 {
	m := map[uint8]uint8{1: 0, 2: 0, 3: 0, 4: 0, 5: 0}
	for k := range m { return k }
	return 0
}
func Deep() uint8 {
	m := map[uint8]uint8{1: 0, 2: 0, 3: 0, 4: 0}
	var s uint8
	for k := range m { s = s*3 + k }
	for k := range m { s = s*5 + k }
	for k := range m { s = s*7 + k }
	return s
}
func Two() uint8 {
	m := map[uint8]uint8{1: 0}
	n := map[uint8]uint8{2: 0}
	for k := range m { return k }
	for k := range n { return k }
	return 0
}
func Dynamic(k uint8) uint8 {
	m := map[uint8]uint8{1: 0, 2: 0}
	m[k] = 1
	for k := range m { return k }
	return 0
}
func Wide() int {
	m := map[int]uint8{1: 0, 2: 0}
	for k := range m { return k }
	return 0
}
func Divide(a uint8) uint8 {
	m := map[uint8]uint8{1: a, 2: 1}
	var s uint8 = 1
	for _, v := range m { s /= v }
	return s
}
`)
	for name, reason := range map[string]string{
		"Between": "mutation during map iteration", "Five": "too many stable map keys",
		"Deep": "map range expansion limit", "Two": "expected one local map",
		"Dynamic": "expected a constant key", "Wide": "expected a local map",
		"Divide": "unsupported range arithmetic",
	} {
		if _, err := core.Load(".", ".", name); err == nil || !strings.Contains(err.Error(), reason) {
			t.Errorf("%s: want %q, got %v", name, reason, err)
		}
	}
	// Each inner traversal has its own Boolean witness after the outer one.
	inner := evalLoad(t, ".", ".", "Inner")
	if inner.MapTraversals != 3 || inner.MapKeys != 2 || !slices.Equal(inner.Inputs, []string{"bool", "bool", "bool"}) {
		t.Fatalf("Inner domain: %+v", inner)
	}
	for w := range uint64(8) {
		o1, o2 := w>>1&1, w>>2&1
		if got := evalWord(t, inner, w&1, o1, o2); got != (1+o1)*4+1+o2 {
			t.Fatalf("Inner %03b: %d", w, got)
		}
	}
	// Two Boolean traversals leave the historical single-witness form.
	bools := evalLoad(t, ".", ".", "Bools")
	if bools.MapTraversals != 2 || bools.MapKeys != 2 || core.ModelAssumptions([]*core.Program{bools})[core.MapOrdersKey] == "" {
		t.Fatalf("Bools domain: %+v", bools)
	}
	for w := range uint64(4) {
		if got := evalWord(t, bools, w&1, w>>1); got != bitWord(w&1 == w>>1) {
			t.Fatalf("Bools %02b: %d", w, got)
		}
	}
	// Constant comparisons with keys resolve. The value 7 maps to 1 in every order.
	branch := evalLoad(t, ".", ".", "Branch")
	for _, w := range orderWitnesses {
		if got := evalWord(t, branch, 9, w); got != 1 {
			t.Fatalf("Branch %d: %d", w, got)
		}
	}
}
