package core_test

import (
	"fmt"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const interfaceFrames = "./testdata/dispatchframes"

func TestInterfaceFrames(t *testing.T) {
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", "linux")
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			raw := runNativeFixture(t, interfaceFrames, "TestNative")
			for i, name := range []string{"Across", "Identity", "Kinds"} {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, interfaceFrames, ".", name)
					restored, model := replayModel(t, p)
					count := 0
					var probes strings.Builder
					for line := range strings.SplitSeq(string(raw), "\n") {
						row, ok := strings.CutPrefix(line, fmt.Sprintf("interfaces/%d ", bits))
						if !ok {
							continue
						}
						var n, across, kinds uint64
						var b, identity bool
						if _, err := fmt.Sscan(row, &n, &b, &across, &identity, &kinds); err != nil {
							t.Fatal(err)
						}
						count++
						args := []core.Value{{Word: n}, {Word: bitWord(b)}}
						expected := []uint64{across, bitWord(identity), kinds}[i]
						for _, q := range []*core.Program{p, restored} {
							got, err := core.Eval(q, args)
							if err != nil || len(got) != 1 || got[0].Word != expected {
								t.Fatalf("%s: %v %v, expected %d", row, got, err, expected)
							}
						}
						output := fmt.Sprint(expected)
						if p.Results[0] == "bool" {
							output = fmt.Sprint(identity)
						}
						oracleExample(&probes, fmt.Sprintf("%d %t", n, b), output)
					}
					if count != 8 {
						t.Fatalf("got %d observations", count)
					}
					checkOracleLean(t, model, probes.String())
				})
			}
		})
	}
}

func TestInterfaceFramesReject(t *testing.T) {
	if _, err := core.Load(interfaceFrames, ".", "Escape"); err == nil {
		t.Error("accepted Escape")
	}
	// The branch chooses the function that gets the new Cell.
	chosen, err := core.Load(interfaceFrames, ".", "Indirect")
	if err != nil {
		t.Fatal(err)
	}
	for b, want := range []uint64{1, 4} {
		out, err := core.Execute(chosen, []core.Value{{Word: uint64(b)}})
		if err != nil || out.Status != core.Returned || out.Results[0].Word != want {
			t.Errorf("Indirect %d: %+v %v, want %d", b, out, err, want)
		}
	}
	// Its Reader can hold unknown types elsewhere, but not here.
	p, err := core.Load(interfaceFrames, ".", "TypedNil")
	if err != nil {
		t.Fatal(err)
	}
	if out, err := core.Execute(p, nil); err != nil || out.Status != core.Panicked {
		t.Errorf("TypedNil: %+v %v", out, err)
	}
	if p, err := core.Load(interfaceFrames, ".", "Open"); err != nil || len(p.UnknownCalls()) == 0 {
		t.Errorf("Open: %v", err)
	}
	// The interface is not nil, but its method panics.
	if got, err := core.Execute(evalLoad(t, interfaceFrames, ".", "TypedNil"), nil); err != nil || got.Status != core.Panicked {
		t.Errorf("TypedNil: %v %v", got, err)
	}
	// A method that changes its struct needs the other model of an interface.
	if got, err := core.Eval(evalLoad(t, interfaceFrames, ".", "Mutating"), nil); err != nil || len(got) != 1 || got[0].Word != 1 {
		t.Errorf("Mutating: %v %v", got, err)
	}
}

// A type parameter's underlying interface describes a constraint. Passing
// the instantiated scalar through an ordinary helper must not box it.
func TestConstraintBeforeInterfaceDispatch(t *testing.T) {
	enterProbeModule(t, `package probe
type Reader interface { Read() uint64 }
type Value struct { N uint64 }
func (v Value) Read() uint64 { return v.N }
func read(r Reader) uint64 { return r.Read() }
func inc[T ~uint64](x T) T { return x+1 }
func forward[T ~uint64](x T) T { return inc(x) }
func Observe(n uint64) uint64 { return read(Value{forward(n)}) }
`)
	p := evalLoad(t, ".", ".", "Observe")
	restored, _ := replayModel(t, p)
	for _, q := range []*core.Program{p, restored} {
		got, err := core.Eval(q, []core.Value{{Word: 41}})
		if err != nil || len(got) != 1 || got[0].Word != 42 {
			t.Fatalf("generic call followed by interface dispatch: %v, %v", got, err)
		}
	}
}
