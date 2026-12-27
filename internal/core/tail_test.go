package core_test

import (
	"encoding/json"
	"fmt"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const tailFixture = "../../testdata/conformance/m42_recursion"

type tailObservation struct {
	Name   string
	Args   []uint64
	Visits int
	Result uint64
	Panic  bool
}

func TestTailRecursionOracle(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			out := runNativeFixture(t, tailFixture, "TestNativeRecursion")
			rows := map[string][]tailObservation{}
			for line := range strings.SplitSeq(string(out), "\n") {
				if data, ok := strings.CutPrefix(line, fmt.Sprintf("recursion/%d ", bits)); ok {
					var r tailObservation
					if err := json.Unmarshal([]byte(data), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			for name, count := range map[string]int{"Search": 7, "Even": 5, "Odd": 5} {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, tailFixture, ".", name)
					if p.Bits != bits || len(rows[name]) != count {
						t.Fatalf("bits=%d rows=%d", p.Bits, len(rows[name]))
					}
					replay, model := replayModel(t, p)
					var probes strings.Builder
					for _, r := range rows[name] {
						r.compare(t, &probes, p, replay)
					}
					checkOracleLean(t, model, probes.String())
				})
			}
		})
	}
}

func (r tailObservation) compare(t *testing.T, probes *strings.Builder, programs ...*core.Program) {
	t.Helper()
	args := fields(r.Args...).Fields
	input := fmt.Sprint(r.Args[0])
	output := fmt.Sprintf(".done %t", r.Result == 1)
	if r.Name == "Search" {
		xs := r.Args[3:]
		args = append([]core.Value{{Slice: xs}}, args[:3]...)
		input = fmt.Sprintf("%s %d %d %d", strings.ReplaceAll(fmt.Sprint(xs), " ", ","), r.Args[0], r.Args[1], r.Args[2])
		output = fmt.Sprintf(".done %d", r.Result)
		if r.Panic {
			output = ".panic"
		}
	}
	for _, p := range programs {
		check := func(v []core.Value, err error) {
			t.Helper()
			if r.Panic {
				if err != core.ErrInvalid || v != nil {
					t.Fatalf("%+v: %v %v", r, v, err)
				}
			} else if err != nil || len(v) != 1 || v[0].Word != r.Result {
				t.Fatalf("%+v: %v %v", r, v, err)
			}
		}
		check(core.Eval(p, args))
		check(core.EvalFuel(p, args, r.Visits))
		if v, err := core.EvalFuel(p, args, r.Visits-1); err != core.ErrFuel || v != nil {
			t.Fatalf("%+v short: %v %v", r, v, err)
		}
	}
	oracleExample(probes, fmt.Sprintf("%s %d", input, r.Visits), output)
	oracleExample(probes, fmt.Sprintf("%s %d", input, r.Visits-1), ".exhausted")
}

func TestTailRecursionBoundary(t *testing.T) {
	enterProbeModule(t, `package probe
func change(xs []uint64,n uint8)uint8{if n==0{return 0};return change(xs[1:],n-1)}
func a(n uint8)bool{if n==0{return true};return b(n-1)}
func b(n uint8)bool{if n==0{return false};return c(n-1)}
func c(n uint8)bool{if n==0{return true};return a(n-1)}
func cycle(n uint8)uint8{return cycle(n)}
func loop(n uint8)uint8{if n==0{return 0};return loop(n)}
`)
	for _, name := range []string{"change", "a"} {
		if _, err := core.Load(".", ".", name); err == nil {
			t.Errorf("accepted %s", name)
		}
	}
	never := evalLoad(t, ".", ".", "cycle")
	if _, err := core.EvalFuel(never, fields(1).Fields, 40); err != core.ErrFuel {
		t.Fatalf("expected exhaustion, got %v", err)
	}
	p := evalLoad(t, ".", ".", "loop")
	if _, err := core.EvalFuel(p, fields(1).Fields, 40); err != core.ErrFuel {
		t.Fatalf("expected exhaustion, got %v", err)
	}
	p.Step.No.Values = nil
	if core.Validate(p) == nil {
		t.Fatal("accepted missing tail argument")
	}
}
