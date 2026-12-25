package core_test

import (
	"fmt"
	"math/rand/v2"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const sprintfFixture = "../../testdata/conformance/m92_sprintf"

// Compare the assumed texts of fmt.Sprintf with the compiled function.
func TestSprintf(t *testing.T) {
	checkTexts(t, sprintfFixture, "sprintf", "TestNativeSprintf", map[string]int{
		"Key": 81, "Label": 13, "Page": 13, "Widths": 13, "Next": 13, "Number": 13, "Constant": 1, "Pairs": 3, "Same": 39, "Both": 13,
	})
}

func TestSprintfAgainstGo(t *testing.T) {
	p := evalLoad(t, sprintfFixture, ".", "Widths")
	random := rand.New(rand.NewPCG(3, 4))
	for i := range 10000 {
		n := random.Uint64() >> (i % 64)
		if i%2 == 1 {
			n = -n
		}
		a, b, c := int8(n), uint8(n>>8), int64(n)
		in := []core.Value{{Word: uint64(a)}, {Word: uint64(b)}, {Word: uint64(c)}, {Word: n}}
		out, err := core.Execute(p, in)
		if err != nil || out.Status != core.Returned {
			t.Fatalf("%d: %+v %v", n, out, err)
		}
		var got strings.Builder
		for _, b := range out.Results[0].Slice {
			got.WriteByte(byte(b))
		}
		if want := fmt.Sprintf("%d %v %d %v", a, b, c, n); got.String() != want {
			t.Fatalf("got %q, want %q", got.String(), want)
		}
	}
}

func TestSprintfAssumption(t *testing.T) {
	for name, want := range map[string]int{"Key": 1, "Constant": 1, "Both": 1, "Level.String": 0} {
		p := evalLoad(t, sprintfFixture, ".", name)
		q, _ := replayModel(t, p)
		for _, p := range []*core.Program{p, q} {
			found := 0
			for key, text := range core.ModelAssumptions([]*core.Program{p}) {
				if strings.HasSuffix(key, ".fmt.Sprintf.text") && strings.HasSuffix(text, core.FormattedText) {
					found++
				}
			}
			if found != want {
				t.Errorf("%s names the assumption %d times", name, found)
			}
		}
	}
}

// Restored IR must state the assumption, and writes only whole numbers.
func TestForgedDecimal(t *testing.T) {
	number := func(p *core.Program) *core.Expr {
		e := p.Entry.Values[0].Args[1]
		if e.Op != "decimal" {
			t.Fatalf("got %s", e.Op)
		}
		return e
	}
	for name, change := range map[string]func(p *core.Program){
		"no assumption": func(p *core.Program) { p.Erased = 0 },
		"text":          func(p *core.Program) { number(p).Args[0] = &core.Expr{Op: "const", Type: "string", Value: "31"} },
		"boolean":       func(p *core.Program) { number(p).Args[0] = &core.Expr{Op: "const", Type: "bool", Value: "true"} },
		"no number":     func(p *core.Program) { number(p).Args = nil },
		"two numbers":   func(p *core.Program) { e := number(p); e.Args = append(e.Args, e.Args[0]) },
		"other type":    func(p *core.Program) { number(p).Type = "int" },
	} {
		p := evalLoad(t, sprintfFixture, ".", "Next")
		if err := core.Validate(p); err != nil {
			t.Fatal(err)
		}
		if change(p); core.Validate(p) == nil {
			t.Errorf("accepted a forged number: %s", name)
		}
	}
}
