package core_test

import (
	"fmt"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/requests"
)

const requestFixture = "./testdata/requests"

// Compare both IR representations with native Go, including byte overflow.
// The method is chosen at the caller and invoked inside the same wrapper.
func TestInterfaceRequest(t *testing.T) {
	for _, tc := range []struct {
		name string
		run  func(uint8) uint8
	}{
		{"Forward", requests.Forward},
		{"Shared", requests.Shared},
		{"TypedNil", requests.TypedNil},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p := evalLoad(t, requestFixture, ".", tc.name)
			if len(p.UnknownCalls()) > 0 {
				t.Fatalf("lost concrete method: %v", p.UnknownCalls())
			}
			restored, model := replayModel(t, p)
			var probes strings.Builder
			for i := 0; i < 256; i++ {
				want := uint64(tc.run(uint8(i)))
				for _, q := range []*core.Program{p, restored} {
					checkEval(t, q, []core.Value{{Word: uint64(i)}}, nil, want)
				}
				if i%127 == 0 || i == 255 {
					result := fmt.Sprint(want)
					if strings.Contains(model, "Outcome") {
						result = ".done " + result
					}
					oracleExample(&probes, fmt.Sprint(i), result)
				}
			}
			if tc.name == "Forward" {
				probes.WriteString("\nexample : ∀ x : BitVec 8, implementation x = x := by decide\n")
			}
			checkOracleLean(t, model, probes.String())
		})
	}
}

func TestInterfaceRequestBranches(t *testing.T) {
	p := evalLoad(t, requestFixture, ".", "Select")
	for _, peek := range []bool{false, true} {
		for _, x := range []uint8{0, 7, 128, 255} {
			checkEval(t, p, []core.Value{{Word: uint64(x)}, {Word: bitWord(peek)}}, nil, uint64(requests.Select(x, peek)))
		}
	}
	p = evalLoad(t, requestFixture, ".", "Panic")
	if result, err := core.Execute(p, []core.Value{{Word: 1}}); err != nil || result.Status != core.Panicked {
		t.Fatalf("typed nil dereference: %+v %v", result, err)
	}
}

func TestInterfaceRequestPointers(t *testing.T) {
	p := evalLoad(t, requestFixture, ".", "Read")
	if len(p.UnknownCalls()) != 0 {
		t.Fatal("request dispatched to outside code")
	}
	x, y := uint8(255), uint8(8)
	ptr := func(x *uint8) core.Value {
		fields := make([]core.Value, 2)
		if x != nil {
			fields[0].Word, fields[1].Word = 1, uint64(*x)
		}
		return core.Value{Fields: fields}
	}
	for _, a := range []*uint8{nil, &x, &y} {
		for _, b := range []*uint8{nil, &x, &y} {
			r := requests.Request{X: 41, P: a, Q: b}
			arg := core.Value{Fields: []core.Value{{Word: 41}, ptr(a), ptr(b)}}
			checkEval(t, p, []core.Value{arg}, nil, uint64(requests.Read(r)))
		}
	}
}

func TestInterfaceRequestEffects(t *testing.T) {
	if requests.FalsePreservation(42) {
		t.Fatal("native mutation did not reach alias")
	}
	// Equal-valued snapshots do not prove that two pointers alias.
	if requests.EqualContents(42) != 0 || requests.SamePointer(42) != 1 {
		t.Fatal("bad pointer identity controls")
	}
	for _, name := range []string{"FalsePreservation", "Escape", "EqualContents", "SamePointer"} {
		if _, err := core.Load(requestFixture, ".", name); err == nil {
			t.Errorf("%s: accepted a write, escape or pointer comparison", name)
		}
	}
}
