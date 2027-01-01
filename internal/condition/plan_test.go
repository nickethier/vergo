package condition

import (
	"bytes"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/logic"
)

const scalar = "../proofbench/testdata/scalar"

func TestScalarCorpus(t *testing.T) {
	report, err := core.Rules(scalar, nil, ".")
	if err != nil {
		t.Fatal(err)
	}
	p, err := generate(report, nil)
	if err != nil {
		t.Fatal(err)
	}
	if len(p.Roots()) != 6 {
		t.Fatal("missing rules")
	}
	for i, root := range p.Roots() {
		rule := report.Rules[i]
		o := root.Claim
		s := o.Spec()
		if root.Origin.Program != name(rule.Program) || len(s.Assumptions)+len(s.Dependencies) != 0 {
			t.Fatalf("unexpected root %+v", root)
		}
		if rule.Name == "RuleOverflow" && s.Width == 64 && fmt.Sprintf("%x", o.ID()) != "8b77a30d70e0364f306fdfc521ed51b38938247fe6fae85b3abefa51adb9f913" {
			t.Fatal("wrong overflow vector")
		}
		if rule.Name == "RuleInverse" {
			want := mustNew(t, logic.Spec{Width: s.Width, Inputs: []logic.Sort{logic.BV8, logic.BV8}, Nodes: []logic.Node{
				{Op: logic.Arg, Sort: logic.BV8}, {Op: logic.Arg, Sort: logic.BV8, Value: 1},
				{Op: logic.Add, Sort: logic.BV8, Args: []uint32{0, 1}}, {Op: logic.Sub, Sort: logic.BV8, Args: []uint32{2, 1}},
				{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{3, 0}},
			}, Conclusion: 4})
			if !bytes.Equal(o.Bytes(), want.Bytes()) {
				t.Fatal("unexpected inverse DAG")
			}
		}
		check := func(args ...uint64) {
			in := make([]core.Value, len(args))
			for i, x := range args {
				in[i].Word = x
			}
			want, err := core.Eval(rule.Program, in)
			if err != nil {
				t.Fatal(err)
			}
			got, err := o.Eval(args)
			if err != nil || got != (want[0].Word == 1) {
				t.Fatalf("%s(%v): %v %v, want %d", rule.Name, args, got, err, want[0].Word)
			}
		}
		switch rule.Name {
		case "RuleFlip":
			check(0)
			check(1)
		case "RuleInverse64":
			bounds := []uint64{0, 1, 2, 255, 256, 1<<32 - 1, 1 << 32, 1<<63 - 1, 1 << 63, 1<<64 - 2, 1<<64 - 1}
			for _, x := range bounds {
				for _, y := range bounds {
					check(x, y)
				}
			}
		case "RuleMax", "RuleInverse", "RuleGuarded", "RuleOverflow":
			for x := range uint64(256) {
				for y := range uint64(256) {
					check(x, y)
				}
			}
		default:
			t.Fatal(rule.Name)
		}
	}
}

func mustNew(t *testing.T, s logic.Spec) *logic.Obligation {
	t.Helper()
	o, err := logic.New(s)
	if err != nil {
		t.Fatal(err)
	}
	return o
}

func fixture(t *testing.T, src string) string {
	t.Helper()
	dir := t.TempDir()
	for file, data := range map[string]string{"go.mod": "module example.org/p\n\ngo 1.26\n", "p_test.go": "package p\n" + src} {
		if err := os.WriteFile(filepath.Join(dir, file), []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

// A guarded rule, two equal roots, a discarded call and a nested call.
const sample = `
func Inc(x uint8) uint8 { return x+1 }
func Wrap(x uint8) uint8 { return Inc(x) }
func RuleSplit(x uint8) bool {
 if x < 128 { return x <= Inc(x) }
 return x <= Wrap(x)
}
func RuleA(x uint8) bool { Inc(x); return x <= Inc(x) }
func RuleB(x uint8) bool { return x <= Inc(x) }
`

func less(t *testing.T, width uint8, k uint64) *logic.Obligation {
	return mustNew(t, logic.Spec{Width: width, Inputs: []logic.Sort{logic.BV8}, Nodes: []logic.Node{
		{Op: logic.Arg, Sort: logic.BV8}, {Op: logic.Const, Sort: logic.BV8, Value: k}, {Op: logic.Lt, Sort: logic.Bool, Args: []uint32{0, 1}},
	}, Conclusion: 2})
}

const pkg = "example.org/p."

func TestCallPaths(t *testing.T) {
	dir := fixture(t, sample)
	run := regexp.MustCompile("RuleSplit$")
	report, err := core.Rules(dir, run, ".")
	if err != nil || len(report.Rules) != 1 {
		t.Fatalf("%v %+v", err, report)
	}
	w := uint8(report.Rules[0].Program.Bits)
	safe := less(t, w, 255)
	cs := []Requires{{pkg + "Inc", "no overflow", safe}, {pkg + "Wrap", "range", less(t, w, 200)}}
	p, err := generate(report, cs)
	if err != nil {
		t.Fatal(err)
	}
	root := p.Roots()[0].Claim
	deps := root.Spec().Dependencies
	if len(deps) != 3 || len(root.Spec().Assumptions) != 0 {
		t.Fatalf("incorrect root %+v", root.Spec())
	}
	for _, id := range deps {
		o, sites := p.Lookup(id)
		if o == nil || len(sites) != 1 || len(o.Spec().Assumptions) != 1 {
			t.Fatalf("missing or leaked assumption: %+v", sites)
		}
		site := sites[0].Site
		spec := o.Spec()
		if neg := spec.Nodes[spec.Assumptions[0]].Op == logic.Not; neg != strings.Contains(site, ".no.") {
			t.Fatal("wrong branch polarity", site)
		}
		if !strings.Contains(site, "p_test.go:") || strings.Contains(site, ":0:") {
			t.Fatal(site)
		}
		for x := range uint64(256) {
			var want bool
			switch {
			case strings.Contains(site, ".yes."):
				want = true
			case strings.Contains(site, ".no.") && strings.HasSuffix(site, "Inc no overflow"):
				want = x < 255
			case strings.Contains(site, ".no.") && strings.HasSuffix(site, "Wrap range"):
				want = x < 200
			default:
				t.Fatal(site)
			}
			if got, err := o.Eval([]uint64{x}); err != nil || got != want {
				t.Fatalf("%s(%d)=%v %v", site, x, got, err)
			}
		}
	}
	if ok, err := root.Eval([]uint64{255}); ok || err != nil {
		t.Fatal("assumed callee premise")
	}
	cs = append(cs, Requires{pkg + "RuleSplit", "first", safe}, Requires{pkg + "RuleSplit", "second", less(t, w, 210)})
	guarded, err := generate(report, cs)
	if err != nil {
		t.Fatal(err)
	}
	if !slices.Equal(guarded.Manifest()[0].Assumptions, []string{"first", "second"}) {
		t.Fatal("lost assumption provenance")
	}
	for _, id := range guarded.Roots()[0].Claim.Spec().Dependencies {
		o, _ := guarded.Lookup(id)
		if len(o.Spec().Assumptions) != 3 {
			t.Fatal("missing root premises")
		}
	}
	if ok, err := guarded.Roots()[0].Claim.Eval([]uint64{255}); !ok || err != nil {
		t.Fatal("missing premise")
	}
}

func TestOccurrencesAndRegeneration(t *testing.T) {
	dir := fixture(t, sample)
	run := regexp.MustCompile("Rule[AB]$")
	report, err := core.Rules(dir, run, ".")
	if err != nil || len(report.Rules) != 2 {
		t.Fatalf("%v %+v", err, report)
	}
	cs := []Requires{{pkg + "Inc", "safe", less(t, uint8(report.Rules[0].Program.Bits), 255)}}
	p, err := generate(report, cs)
	if err != nil {
		t.Fatal(err)
	}
	roots := p.Roots()
	if len(roots) != 2 || roots[0].Claim.ID() != roots[1].Claim.ID() {
		t.Fatal("expected two identical root claims")
	}
	_, origins := p.Lookup(roots[0].Claim.ID())
	deps := roots[0].Claim.Spec().Dependencies
	if len(origins) != 2 || len(deps) != 1 {
		t.Fatal("missing occurrence or duplicate dependency")
	}
	dep, sites := p.Lookup(deps[0])
	if len(sites) != 3 || sites[0] == sites[1] {
		t.Fatalf("lost call sites: %+v", sites)
	}
	*roots[0].Claim = logic.Obligation{}
	*dep = logic.Obligation{}
	sites[0] = logic.Origin{}
	p.Manifest()[0].Program = ""
	if err := p.Validate(dir, run, cs, "."); err != nil {
		t.Fatal(err)
	}
	if err := p.Validate(dir, run, nil, "."); err == nil {
		t.Fatal("ignored missing contract")
	}
	p.roots = p.roots[:1]
	if err := p.Validate(dir, run, cs, "."); err == nil {
		t.Fatal("accepted missing duplicate root")
	}
}

func TestFailClosed(t *testing.T) {
	dir := fixture(t, `
func RuleA(x uint8) bool {return x == x}
func RuleB(x uint8) bool {if x < 3 {return true}; _ = 1/x; return true}
func RuleC(x uint8) bool {println(x);return true}
func RuleD(x uint8) bool {if x == 0 {panic("bad")}; return true}
func RuleE(x uint8) bool {return x*x == x}
func RuleF(x uint8) bool {return x%3 == x}
`)
	all, err := core.Rules(dir, nil, ".")
	if err != nil || len(all.Rules) != 6 {
		t.Fatalf("%v %+v", err, all)
	}
	for _, rule := range all.Rules[1:] {
		if rule.Name == "RuleE" {
			o, _, err := InventoryGoal(rule)
			if err != nil {
				t.Fatal(err)
			}
			if ok, err := o.Eval([]uint64{2}); err != nil || ok {
				t.Fatalf("multiplication: %v, %v", ok, err)
			}
			continue
		}
		report := core.RuleReport{Rules: []core.Rule{all.Rules[0], rule}}
		if p, err := generate(report, nil); err == nil || p != nil || !strings.Contains(err.Error(), "p_test.go:") {
			t.Errorf("%s yielded %v %v", rule.Name, p, err)
		}
	}
	if p, err := generate(core.RuleReport{}, nil); p != nil || err == nil {
		t.Fatal("accepted empty selection")
	}
	if p, err := generate(core.RuleReport{Rules: all.Rules[:1], Errors: []core.DiscoveryIssue{{Message: "bad package"}}}, nil); p != nil || err == nil {
		t.Fatal("ignored discovery error")
	}
}

func TestRejectInvalidInputs(t *testing.T) {
	dir := fixture(t, sample)
	report, err := core.Rules(dir, regexp.MustCompile("RuleB$"), ".")
	if err != nil || len(report.Rules) != 1 {
		t.Fatalf("%v %+v", err, report)
	}
	p := report.Rules[0].Program
	w := uint8(p.Bits)
	ok := less(t, w, 200)
	hidden := ok.Spec()
	hidden.Assumptions = []uint32{hidden.Conclusion}
	deps := ok.Spec()
	deps.Dependencies = []logic.ID{ok.ID()}
	wrong := ok.Spec()
	wrong.Inputs[0] = logic.BV64
	wrong.Nodes[0].Sort = logic.BV64
	wrong.Nodes[1].Sort = logic.BV64
	for _, cs := range [][]Requires{
		{{pkg + "Unknown", "bad", ok}},
		{{pkg + "Inc", "", ok}},
		{{pkg + "Inc", "a", ok}, {pkg + "Inc", "a", ok}},
		{{pkg + "Inc", "bad", nil}},
		{{pkg + "Inc", "bad", new(logic.Obligation)}},
		{{pkg + "Inc", "bad", less(t, 96-w, 255)}},
		{{pkg + "Inc", "bad", mustNew(t, hidden)}},
		{{pkg + "Inc", "bad", mustNew(t, deps)}},
		{{pkg + "Inc", "bad", mustNew(t, wrong)}},
	} {
		if plan, err := generate(report, cs); plan != nil || err == nil {
			t.Fatalf("accepted invalid contract: %+v", cs)
		}
	}
	badBudget := []Requires{{pkg + "Inc", strings.Repeat("x", logic.MaxBytes), ok}}
	if plan, err := generate(report, badBudget); plan != nil || !errors.Is(err, logic.ErrLimit) {
		t.Fatal("unbounded contract metadata")
	}
	saved := p.Callees[0]
	p.Callees[0] = p
	if plan, err := generate(report, nil); plan != nil || err == nil {
		t.Fatal("accepted recursive call graph")
	}
	p.Callees[0] = saved
	p.Entry.Checks = nil
	if plan, err := generate(report, nil); plan != nil || err == nil {
		t.Fatal("accepted unchecked call")
	}
}

func TestSubstitutionAndFreshness(t *testing.T) {
	dir := fixture(t, `func Inc(x uint8) uint8 {return x+1}
func RuleR(x uint8) bool {return Inc(x+1)==x+2}`)
	p, err := Generate(dir, nil, nil, ".")
	if err != nil {
		t.Fatal(err)
	}
	w := p.Roots()[0].Claim.Spec().Width
	cs := []Requires{{pkg + "Inc", "safe", less(t, w, 255)}}
	p, err = Generate(dir, nil, cs, ".")
	if err != nil {
		t.Fatal(err)
	}
	dep, _ := p.Lookup(p.Roots()[0].Claim.Spec().Dependencies[0])
	for x := range uint64(256) {
		if ok, err := dep.Eval([]uint64{x}); err != nil || ok != (x != 254) {
			t.Fatalf("bad substitution at %d", x)
		}
	}
	// Moving a declaration preserves claim bytes but changes the manifest.
	file := filepath.Join(dir, "p_test.go")
	data, err := os.ReadFile(file)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(file, append([]byte("\n"), data...), 0600); err != nil {
		t.Fatal(err)
	}
	current, err := Generate(dir, nil, cs, ".")
	if err != nil {
		t.Fatal(err)
	}
	if current.Roots()[0].Claim.ID() != p.Roots()[0].Claim.ID() || current.Manifest()[0].Location == p.Manifest()[0].Location {
		t.Fatal("unexpected source binding")
	}
	if err := p.Validate(dir, nil, cs, "."); err == nil {
		t.Fatal("accepted stale plan")
	}
}

// The static call graph is small, but each call doubles the inlined work.
func TestExpansionBudget(t *testing.T) {
	var src strings.Builder
	src.WriteString("func F0(x uint8) uint8 {return x}\n")
	for i := 1; i <= 15; i++ {
		fmt.Fprintf(&src, "func F%d(x uint8) uint8 {return F%d(x)+F%d(x)}\n", i, i-1, i-1)
	}
	src.WriteString("func RuleMany(x uint8) bool {return F15(x)==x}\n")
	if p, err := Generate(fixture(t, src.String()), nil, nil, "."); p != nil || !errors.Is(err, logic.ErrLimit) {
		t.Fatalf("expected expansion limit, got %v %v", p, err)
	}
}
