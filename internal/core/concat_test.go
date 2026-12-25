package core_test

import (
	"maps"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

func TestConcatUses(t *testing.T) {
	const dir = "testdata/concat"
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			runNativeFixture(t, dir, "TestNative")
			// A text that the function returns is computed, not erased.
			escape, err := core.Load(dir, ".", "Escape")
			if err != nil {
				t.Fatal(err)
			}
			for name := range core.ModelAssumptions([]*core.Program{escape}) {
				if strings.HasPrefix(name, "erased.") && strings.HasSuffix(name, ".strconv.Itoa") {
					t.Fatalf("erased observable strconv.Itoa: %s", name)
				}
			}
			names := []string{"Pair", "Tri", "Chain", "Group", "Size", "Shared", "Fault"}
			roots, err := core.LoadRoots(dir, ".", names)
			if err != nil {
				t.Fatal(err)
			}
			for _, p := range roots {
				t.Run(p.Function, func(t *testing.T) { checkConcat(t, p) })
			}
		})
	}
}

func checkConcat(t *testing.T, p *core.Program) {
	q, model := replayModel(t, p)
	rules := core.ModelAssumptions([]*core.Program{p})
	if !maps.Equal(rules, core.ModelAssumptions([]*core.Program{q})) {
		t.Fatal("assumptions changed on replay")
	}
	for _, op := range []string{"errors.New", "concat", "strconv.Itoa"} {
		want := p.Function == "Fault" || (p.Function == "Shared" && op == "errors.New")
		got := rules["erased."+p.Package+"."+p.Function+"."+op] != ""
		if got != want {
			t.Fatalf("erasure %s: %v", op, rules)
		}
	}
	var probes strings.Builder
	if p.Function == "Fault" {
		for _, r := range []*core.Program{p, q} {
			out, err := core.Execute(r, []core.Value{{Word: 0}})
			if err != nil || out.Status != core.Panicked || out.Cause != core.ErrDivideByZero {
				t.Fatalf("Fault(0): %+v %v", out, err)
			}
			out, err = core.Execute(r, []core.Value{{Word: 1}})
			if err != nil || out.Status != core.Returned || len(out.Results) != 1 || out.Results[0].Word != 1 {
				t.Fatalf("Fault(1): %+v %v", out, err)
			}
		}
		oracleExample(&probes, "0", ".panic")
		oracleExample(&probes, "1", ".done true")
	} else {
		const a, b, c, d = "π", "\x00\xff", "?", "z"
		args := []core.Value{stringValue(a), stringValue(b), stringValue(c), stringValue(d)}[:len(p.Inputs)]
		var inputs []string
		for _, v := range args {
			inputs = append(inputs, leanNatList(v.Slice))
		}
		stringsByName := map[string]string{
			"Pair": a + b, "Tri": a + b + c, "Chain": a + b + "!",
			"Group": a + b + c + d, "Shared": a + b + "!",
		}
		want := stringValue(stringsByName[p.Function])
		output := leanNatList(want.Slice)
		if p.Function == "Size" {
			want = core.Value{Word: 5}
			output = "5"
		}
		for _, r := range []*core.Program{p, q} {
			out, err := core.Execute(r, args)
			if err != nil || out.Status != core.Returned || len(out.Results) != 1 || out.Results[0].Word != want.Word || !slices.Equal(out.Results[0].Slice, want.Slice) {
				t.Fatalf("got %+v %v, want %+v", out, err, want)
			}
		}
		oracleExample(&probes, strings.Join(inputs, " "), output)
	}
	checkOracleLean(t, model, probes.String())
}
