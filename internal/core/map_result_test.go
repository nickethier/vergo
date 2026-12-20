package core_test

import (
	_ "embed"
	"fmt"
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

//go:embed testdata/mapresult/proof.lean
var copyProof string

func TestMapResults(t *testing.T) {
	const dir = "./testdata/mapresult"
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			runNativeFixture(t, dir, "TestNativeResults")
			for _, name := range []string{"Copy", "Choose"} {
				p := evalLoad(t, dir, ".", name)
				q, model := replayModel(t, p)
				var probes strings.Builder
				for _, tc := range []struct {
					id     uint64
					before [4]uint64
				}{
					{0, [4]uint64{1, 0, 1, 7}}, {1, [4]uint64{}}, {1, [4]uint64{1, 0, 1, 7}}, {1, [4]uint64{0, 13, 1, 7}},
				} {
					for _, alias := range []bool{false, true} {
						if name == "Copy" && alias {
							continue
						}
						s := tc.before
						before := fields(s[:]...)
						pad := fields(0, 0, 0, 0)
						args := []core.Value{{Word: tc.id}, {}, before, pad}
						input := fmt.Sprintf("%d 0 %s ⟨false,0,false,0⟩", tc.id, mapSnapshot(s))
						if name == "Choose" {
							args = append(args, core.Value{Word: bitWord(alias)})
							input += fmt.Sprintf(" %t", alias)
						}
						tag := uint64(3)
						if tc.id == 0 {
							tag = 0
							s = [4]uint64{}
						} else if alias {
							tag = 1
						} else if s[0] == 0 {
							s[1] = 0
						}
						result := core.Value{Fields: []core.Value{{Word: tag}, fields(s[:]...)}}
						for _, prog := range []*core.Program{p, q} {
							got, err := core.Eval(prog, args)
							if err != nil || !reflect.DeepEqual(got, []core.Value{result, before, pad}) {
								t.Fatalf("%s %s: %v %v", name, input, got, err)
							}
						}
						oracleExample(&probes, input, fmt.Sprintf("(⟨%d,%s⟩,%s,⟨false,0,false,0⟩)", tag, mapSnapshot(s), mapSnapshot(tc.before)))
					}
				}
				if name == "Copy" {
					fmt.Fprintf(&probes, "\nabbrev Token := BitVec %d\n%s\n", p.Bits, copyProof)
				}
				checkOracleLean(t, model, probes.String())
				// A forged alias of a nil root is invalid even if the data fields match.
				n := q.Entry
				for n.Kind == "branch" {
					n = n.Yes
				}
				n.Values[0].Args[0].Value = "1"
				if core.Validate(q) == nil {
					t.Fatal("accepted alias of nil root")
				}
			}
		})
	}
}

func TestReturnedAlias(t *testing.T) {
	const dir = "./testdata/mapresult"
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			runNativeFixture(t, dir, "TestNativeRemove")
			p := evalLoad(t, dir, ".", "Remove")
			q, model := replayModel(t, p)
			var probes strings.Builder
			for _, id := range []uint64{1, 2} {
				a, b, empty := fields(0, 0, 1, 7), fields(0, 0, 1, 8), fields(0, 0, 0, 0)
				args := []core.Value{{Word: 1}, {Word: id}, a, b}
				first := "⟨false,0,true,7⟩"
				if id == 1 {
					a = empty
					first = "⟨false,0,false,0⟩"
				}
				result := core.Value{Fields: []core.Value{{Word: id}, empty}}
				for _, prog := range []*core.Program{p, q} {
					got, err := core.Eval(prog, args)
					if err != nil || !reflect.DeepEqual(got, []core.Value{result, a, empty}) {
						t.Fatalf("second root %d: %v %v", id, got, err)
					}
				}
				oracleExample(&probes, fmt.Sprintf("1 %d ⟨false,0,true,7⟩ ⟨false,0,true,8⟩", id), fmt.Sprintf("(⟨%d,⟨false,0,false,0⟩⟩,%s,⟨false,0,false,0⟩)", id, first))
			}
			checkOracleLean(t, model, probes.String())
		})
	}
}
