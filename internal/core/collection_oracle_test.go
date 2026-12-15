package core_test

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"os/exec"
	"reflect"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

const collectionFixture = "../../testdata/conformance/m14_typed_collections"

type collectionObservation struct {
	Name   string
	Input  []uint64
	Index  int
	Output []uint64
	Panic  bool
}

func TestCollectionOracle(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			cmd := exec.Command("go", "test", "-count=1", "-run", "^TestNativeCollections$", "-v", ".")
			cmd.Dir = collectionFixture
			raw, err := cmd.CombinedOutput()
			if err != nil {
				t.Fatalf("%v: %s", err, raw)
			}
			var rows []collectionObservation
			prefix := []byte(fmt.Sprintf("collections/%d/: ", bits))
			for line := range bytes.SplitSeq(raw, []byte("\n")) {
				if data, ok := bytes.CutPrefix(line, prefix); ok {
					if err := json.Unmarshal(data, &rows); err != nil {
						t.Fatal(err)
					}
				}
			}
			for name, count := range map[string]int{"ByteAt": 7, "WordAt": 7, "UInt32At": 6, "UInt64At": 6, "Replace": 6, "Swap": 6} {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, collectionFixture, ".", name)
					if p.Bits != bits {
						t.Fatalf("wrong target width %d", p.Bits)
					}
					var probes strings.Builder
					observed := 0
					for _, row := range rows {
						if row.Name != name {
							continue
						}
						row.check(t, p, &probes)
						observed++
					}
					if observed != count {
						t.Fatalf("got %d observations, want %d", observed, count)
					}
					if _, err := exec.LookPath("lean"); err != nil {
						t.Skip("Lean required for translation checks")
					}
					model, err := core.Render(p, "auto")
					if err != nil {
						t.Fatal(err)
					}
					if _, out, err := check.Run(model + probes.String() + pageOracleAudit); err != nil {
						t.Fatalf("%v: %.1000s", err, out)
					}
				})
			}
		})
	}
}

func (r collectionObservation) check(t *testing.T, p *core.Program, probes *strings.Builder) {
	t.Helper()
	args := []core.Value{{Slice: slices.Clone(r.Input)}, {Word: uint64(r.Index)}}
	input := fmt.Sprintf("%s (%d)", leanNatList(r.Input), r.Index)
	array := r.Name == "Replace" || r.Name == "Swap"
	if array {
		input = "#v" + input
	}
	if r.Name == "Replace" {
		args = append(args, core.Value{Word: 254})
		input += " 254"
	}
	got, err := core.Eval(p, args)
	if !slices.Equal(args[0].Slice, r.Input) {
		t.Fatalf("mutated input on %s", input)
	}
	result := ".panic"
	if r.Panic {
		if !errors.Is(err, core.ErrInvalid) || got != nil {
			t.Fatalf("%s: expected bounds failure, got %v %v", input, got, err)
		}
	} else {
		var want []core.Value
		if array {
			if len(r.Output) != 8 {
				t.Fatalf("expected two arrays, got %v", r.Output)
			}
			before, after := r.Output[:4], r.Output[4:]
			want = []core.Value{{Slice: before}, {Slice: after}}
			result = fmt.Sprintf(".done (#v%s, #v%s)", leanNatList(before), leanNatList(after))
		} else {
			if len(r.Output) != 1 {
				t.Fatalf("expected one scalar, got %v", r.Output)
			}
			want = []core.Value{{Word: r.Output[0]}}
			result = fmt.Sprintf(".done %d", r.Output[0])
		}
		if err != nil || !reflect.DeepEqual(got, want) {
			t.Fatalf("%s: got %v %v, want %v", input, got, err, want)
		}
		if array {
			// Both returned arrays have independent storage even when a
			// self-swap leaves them byte-for-byte identical.
			got[0].Slice[0] ^= 1
			if !slices.Equal(got[1].Slice, want[1].Slice) || !slices.Equal(args[0].Slice, r.Input) {
				t.Fatalf("first result aliases another array on %s", input)
			}
			got[1].Slice[1] ^= 1
			if !slices.Equal(args[0].Slice, r.Input) {
				t.Fatalf("updated result aliases input on %s", input)
			}
		}
	}
	// Pre-existing uint64 windows expose bounds failure through Option.
	if r.Name == "UInt64At" {
		result = "none"
		if !r.Panic {
			result = fmt.Sprintf("some %d", r.Output[0])
		}
	}
	for _, fn := range []string{"implementation", "interpreted"} {
		fmt.Fprintf(probes, "\nexample : %s %s = %s := by decide\n", fn, input, result)
	}
}
