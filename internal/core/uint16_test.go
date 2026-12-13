package core_test

import (
	"fmt"
	"os/exec"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

const words16Fixture = "testdata/words16"

type word16Observation struct {
	code, backup, projected uint64
	listed, different, same bool
}

func nativeWords16(t *testing.T, bits int) []word16Observation {
	t.Helper()
	cmd := exec.Command("go", "test", "-count=1", "-run", "^TestNativeOracle$", "-v", ".")
	cmd.Dir = words16Fixture
	raw, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("native uint16 oracle: %v\n%s", err, raw)
	}
	if !strings.Contains(string(raw), fmt.Sprintf("bits: %d\n", bits)) {
		t.Fatalf("native oracle did not use %d-bit architecture:\n%s", bits, raw)
	}
	var observations []word16Observation
	for _, line := range strings.Split(string(raw), "\n") {
		data, ok := strings.CutPrefix(line, "oracle: ")
		if !ok {
			continue
		}
		var w word16Observation
		if _, err := fmt.Sscan(data, &w.code, &w.backup, &w.projected, &w.listed, &w.different, &w.same); err != nil {
			t.Fatalf("invalid native observation: %s: %v", line, err)
		}
		observations = append(observations, w)
	}
	if len(observations) != 5 {
		t.Fatalf("missing native observations: %s", raw)
	}
	return observations
}

func TestUint16Differential(t *testing.T) {
	_, leanErr := exec.LookPath("lean")
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for arch, bits := range map[string]int{"amd64": 64, "386": 32} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			observations := nativeWords16(t, bits)
			roots, err := core.LoadRoots(words16Fixture, ".", []string{"Project", "Listed", "Different", "Same"})
			if err != nil {
				t.Fatal(err)
			}
			for _, p := range roots {
				t.Run(p.Function, func(t *testing.T) {
					model, abi, err := core.RenderWithInterface(p, "auto")
					if err != nil {
						t.Fatal(err)
					}
					if p.Bits != bits || abi.Bits != bits {
						t.Fatalf("expected %d-bit target, got IR %d and ABI %d", bits, p.Bits, abi.Bits)
					}
					first := abi.Binders[0].Value
					if p.Function == "Same" {
						requireWord16Domain(t, first)
						requireWord16Domain(t, abi.Binders[1].Value)
					} else {
						if len(first.Fields) != 5 {
							t.Fatalf("missing record fields: %+v", first)
						}
						requireWord16Domain(t, first.Fields[1].Value)
						requireWord16Domain(t, first.Fields[3].Value)
						badInput := fields(1, 2, 0, 65536, 3)
						checkEval(t, p, []core.Value{badInput}, core.ErrInvalid)
					}
					if p.Function == "Project" {
						requireWord16Domain(t, abi.Results[0])
					}
					var probes strings.Builder
					for _, w := range observations {
						input := []core.Value{fields(1<<32-1, w.backup, 1, w.code, 1<<64-1)}
						args := fmt.Sprintf("⟨4294967295,%d,true,%d,18446744073709551615⟩", w.backup, w.code)
						want, leanWant := w.projected, fmt.Sprint(w.projected)
						switch p.Function {
						case "Listed":
							want, leanWant = bitWord(w.listed), fmt.Sprint(w.listed)
						case "Different":
							want, leanWant = bitWord(w.different), fmt.Sprint(w.different)
						case "Same":
							input = []core.Value{{Word: w.code}, {Word: w.backup}}
							args = fmt.Sprintf("%d %d", w.code, w.backup)
							want, leanWant = bitWord(w.same), fmt.Sprint(w.same)
						}
						checkEval(t, p, input, nil, want)
						for _, impl := range []string{"implementation", "interpreted"} {
							fmt.Fprintf(&probes, "\nexample : %s %s = %s := by decide\n", impl, args, leanWant)
						}
					}
					if leanErr != nil {
						t.Skip("Lean required for executable and quoted probes")
					}
					if _, out, err := check.Run(model + probes.String() + signedAgreementAudit); err != nil {
						t.Fatalf("%v\n%.2000s", err, out)
					}
				})
			}
		})
	}
}

func requireWord16Domain(t *testing.T, v core.RenderValue) {
	t.Helper()
	if v.GoType != "uint16" || v.LeanType != "BitVec 16" || v.Width != 16 || v.Signed || v.Min != "0" || v.Max != "65535" {
		t.Fatalf("invalid uint16 domain: %+v", v)
	}
}

func TestUint16Discovery(t *testing.T) {
	report, err := core.Discover(words16Fixture, ".")
	if err != nil || report.Stats.LoadErrors != 0 || len(report.Packages) != 1 ||
		report.Stats.Candidates != 4 || report.Stats.Blocked != 10 {
		t.Fatalf("discovering uint16 fixture: %+v, %v", report, err)
	}
	for _, s := range report.Packages[0].Symbols {
		t.Run(s.Selector, func(t *testing.T) {
			switch s.Selector {
			case "Project", "Listed", "Different", "Same":
				if s.Status != "candidate" {
					t.Fatalf("not a candidate: %+v", s)
				}
			default:
				if s.Status != "blocked" || !s.SignatureSupported || s.Blocker == nil || s.Blocker.Location == nil ||
					!strings.HasPrefix(s.Blocker.Code, "unsupported_") {
					t.Fatalf("missing source blocker for unsupported operation: %+v", s)
				}
			}
		})
	}
}

func TestUint16RejectsMalformedIR(t *testing.T) {
	literal := func(typ, value string) *core.Expr {
		return &core.Expr{Op: "const", Type: typ, Value: value}
	}
	word := literal("uint16", "32768")
	fixed := literal("uint64", "1")
	for name, e := range map[string]*core.Expr{
		"negative":    literal("uint16", "-1"),
		"overflow":    literal("uint16", "65536"),
		"mismatch":    {Op: "==", Type: "bool", Args: []*core.Expr{word, fixed}},
		"order":       {Op: "<", Type: "bool", Args: []*core.Expr{word, word}},
		"add":         {Op: "+", Type: "uint16", Args: []*core.Expr{word, word}},
		"mask":        {Op: "&", Type: "uint16", Args: []*core.Expr{word, word}},
		"min":         {Op: "min", Type: "uint16", Args: []*core.Expr{word, word}},
		"complement":  {Op: "complement", Type: "uint16", Args: []*core.Expr{word}},
		"shift word":  {Op: "<<", Type: "uint16", Args: []*core.Expr{word, fixed}},
		"shift count": {Op: ">>", Type: "uint64", Args: []*core.Expr{fixed, word}},
		"convert in":  {Op: "convert", Type: "uint16", Args: []*core.Expr{fixed}},
		"convert out": {Op: "convert", Type: "uint64", Args: []*core.Expr{word}},
	} {
		t.Run(name, func(t *testing.T) {
			for _, bits := range []int{32, 64} {
				p := &core.Program{
					Version: 1, Bits: bits, Results: []string{e.Type},
					Entry: &core.Node{Kind: "return", Values: []*core.Expr{e}},
				}
				if err := core.Validate(p); err == nil {
					t.Fatalf("accepted invalid uint16 IR for %d-bit target: %+v", bits, e)
				}
			}
		})
	}
}
