package core_test

import (
	"fmt"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const stableRangeFixture = "../../testdata/conformance/m43_range"

func TestStableRange(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for arch, bits := range map[string]int{"amd64": 64, "386": 32} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			data := runNativeFixture(t, stableRangeFixture, "TestNativeRange")
			for _, name := range []string{"Sum", "First"} {
				p := evalLoad(t, stableRangeFixture, ".", name)
				q, model := replayModel(t, p)
				if p.Bits != bits || !p.MapOrder || !q.MapOrder || core.ModelAssumptions([]*core.Program{q})["map_order"] == "" {
					t.Fatal("missing order or wrong width")
				}
				var probes strings.Builder
				count := 0
				for line := range strings.SplitSeq(string(data), "\n") {
					raw, ok := strings.CutPrefix(line, fmt.Sprintf("range/%d ", bits))
					if !ok {
						continue
					}
					count++
					var a, b, sum uint64
					var first bool
					if _, err := fmt.Sscan(raw, &a, &b, &sum, &first); err != nil {
						t.Fatal(err)
					}
					matched := false
					for _, order := range []bool{false, true} {
						args := []core.Value{{Word: a}, {Word: b}, {Word: bitWord(order)}}
						input := fmt.Sprintf("%d %d %t", a, b, order)
						want, output := sum, fmt.Sprint(sum)
						if name == "First" {
							// Native need only agree with one possible order. Independently
							// check that the model realizes both outcomes, even on a fixed runtime.
							args = args[2:]
							input = fmt.Sprint(order)
							want, output = bitWord(order), input
						}
						for _, program := range []*core.Program{p, q} {
							got, err := core.Eval(program, args)
							if err != nil || len(got) != 1 || got[0].Word != want {
								t.Fatalf("%s %s: %v %v", name, input, got, err)
							}
							if got[0].Word == bitWord(first) {
								matched = true
							}
						}
						oracleExample(&probes, input, output)
					}
					if name == "First" && !matched {
						t.Fatal("missing native first key")
					}
				}
				if count != 5 {
					t.Fatalf("observations: %d", count)
				}
				checkOracleLean(t, model, probes.String())
				q.MapOrder = false
				if core.Validate(q) == nil {
					t.Fatal("accepted stripped witness marker")
				}
				q.MapOrder = true
				q.Entry.Cond = q.Entry.Yes.Values[0]
				if core.Validate(q) == nil {
					t.Fatal("accepted missing order selector")
				}
			}
		})
	}
}

func TestStableRangeBounds(t *testing.T) {
	enterProbeModule(t, `package probe
func Empty()uint8{m:=make(map[bool]uint8);var n uint8;for _,v:=range m{n+=v};return n}
func Overwrite()uint8{m:=map[bool]uint8{true:9};m[true]=7;var n uint8;for _,v:=range m{n+=v};return n}
func Alias()bool{m:=map[bool]uint8{true:9};a:=m;for k:=range m{a[false]=0;return k};return false}
func Reset()bool{m:=map[bool]uint8{};for k:=range m{clear(m);return k};return false}
func Pick()uint8{m:=map[uint8]uint8{1:9,2:8};for k:=range m{return k};return 0}
func Caller()uint8{return Pick()}
`)
	for _, name := range []string{"Alias", "Reset", "Caller"} {
		if _, err := core.Load(".", ".", name); err == nil {
			t.Fatalf("accepted %s", name)
		}
	}
	for name, want := range map[string]uint64{"Empty": 0, "Overwrite": 7} {
		p := evalLoad(t, ".", ".", name)
		for order := range uint64(2) {
			got, err := core.Eval(p, []core.Value{{Word: order}})
			if err != nil || len(got) != 1 || got[0].Word != want {
				t.Fatalf("%s: %v %v", name, got, err)
			}
		}
	}
}
