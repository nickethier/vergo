package core_test

import (
	"errors"
	"fmt"
	"math/rand/v2"
	"reflect"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/windowloops"
)

const windowFixture = "testdata/windowloops"

// Functions that write a slice in three or more loops do in the model what the
// compiled code does, also when they panic. A few inputs also run in Lean.
func TestWindowLoops(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for _, arch := range []string{"amd64", "386"} {
		t.Setenv("GOARCH", arch)
		for name, native := range map[string]func([]uint64, []int){
			"Rows":    func(xs []uint64, n []int) { windowloops.Rows(xs, n[0]) },
			"Sides":   func(xs []uint64, n []int) { windowloops.Sides(xs, n[0], n[1]) },
			"Carried": func(xs []uint64, n []int) { windowloops.Carried(xs, n[0], n[1]) },
			"Five":    func(xs []uint64, n []int) { windowloops.Five(xs, n[0], n[1]) },
			"Halves":  func(xs []uint64, n []int) { windowloops.Halves(xs, n[0], n[1], n[2]) },
		} {
			t.Run(arch+"/"+name, func(t *testing.T) {
				p := evalLoad(t, windowFixture, ".", name)
				ints := len(p.Inputs) - 1
				random := rand.New(rand.NewPCG(1, 2))
				panics, returns := 0, 0
				var probes strings.Builder
				for range 3000 {
					xs := make([]uint64, random.IntN(9))
					for i := range xs {
						xs[i] = random.Uint64N(12)
					}
					n := make([]int, ints)
					args := []core.Value{{Slice: slices.Clone(xs)}}
					input := insertionList(xs)
					for i := range n {
						n[i] = random.IntN(len(xs) + 2)
						args = append(args, core.Value{Word: uint64(n[i])})
						input += fmt.Sprintf(" %d", n[i])
					}
					want, panicked := slices.Clone(xs), false
					func() {
						defer func() { panicked = recover() != nil }()
						native(want, n)
					}()
					got, err := core.Eval(p, args)
					output := "none"
					if panicked {
						panics++
						if err == nil || errors.Is(err, core.ErrFuel) {
							t.Fatalf("%v %v: got %v, %v, want a panic", xs, n, got, err)
						}
					} else {
						returns++
						output = "some " + insertionList(want)
						if err != nil || len(got) != 1 || !slices.Equal(got[0].Slice, want) {
							t.Fatalf("%v %v: got %v, %v, want %v", xs, n, got, err, want)
						}
					}
					if len(xs) > 2 && len(xs) < 5 && (panicked && panics < 60 || !panicked && returns < 60) {
						fmt.Fprintf(&probes, "example : implementation %s = %s := by decide +kernel\n", input, output)
					}
				}
				if returns < 100 || name != "Rows" && name != "Halves" && panics < 100 {
					t.Fatalf("%d returns and %d panics", returns, panics)
				}
				_, model := replayModel(t, p)
				checkOracleLean(t, model, probes.String())
			})
		}
	}
}

func TestWindowLoopBoundaries(t *testing.T) {
	t.Setenv("GOWORK", "off")
	for name, want := range map[string]string{
		"KeptElement": "unsupported live value at loop header",
		"KeptAddress": "unsupported live value at loop header",
		"Shorter":     "unsupported live value at loop header",
		"Replaced":    "loop",
		"PartCall":    "xs[1:]",
		"Jumps":       "cycle or excessive path expansion",
		"Nine":        "multiple loop headers",
	} {
		if _, err := core.Load(windowFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
	// The tags and registers of the layout are fixed.
	p := evalLoad(t, windowFixture, ".", "Five")
	for name, slots := range map[string][]string{
		"number register": {"bool", "bool", "bool", "int", "int", "uint64", "int", "[]uint64"},
		"memory missing":  {"bool", "bool", "bool", "int", "int", "int", "int", "int"},
		"tag missing":     {"bool", "bool", "int", "int", "int", "int", "int", "[]uint64"},
	} {
		if !reflect.DeepEqual(p.Slots, []string{"bool", "bool", "bool", "int", "int", "int", "int", "[]uint64"}) {
			t.Fatalf("slots %v", p.Slots)
		}
		q := *p
		q.Slots = slots
		if err := core.Validate(&q); err == nil {
			t.Errorf("accepted %s", name)
		}
	}
}
