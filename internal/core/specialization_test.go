package core_test

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os/exec"
	"slices"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const specializationFixture = "../../testdata/conformance/m19_specialization"

func TestSpecialization(t *testing.T) {
	t.Setenv("GOWORK", "off")
	for _, name := range []string{"At[]", "At[Words]", "At[Word,Word]", "At[Words,Octet]", "At[Words,T]", "Mixed[Word]", "Forward[string]", "Forward[Mixed]", "Forward[1]", "Forward[float64]", "Forward[_]", "Forward[Octet,]"} {
		if _, err := core.Load(specializationFixture, ".", name); err == nil {
			t.Errorf("accepted %s", name)
		}
	}
	roots, err := core.LoadRoots(specializationFixture, ".", []string{"At[[]Octet,Octet]", "At[[]Code, Code]", "SameWidth", "Mixed"})
	if err != nil {
		t.Fatal(err)
	}
	a, _ := json.Marshal(roots[0])
	b, _ := json.Marshal(roots[1])
	if !slices.Equal(roots[0].Inputs, roots[1].Inputs) || bytes.Equal(a, b) {
		t.Fatal("lost nominal type evidence")
	}
	for _, p := range roots[2:] {
		if len(p.Callees) != 2 || slices.Equal(p.Callees[0].TypeArgs, p.Callees[1].TypeArgs) {
			t.Fatal("shared callee for distinct instances")
		}
	}
	for _, p := range roots[3].Callees {
		if !slices.Equal(p.TypeArgs, p.Callees[0].TypeArgs) {
			t.Fatal("unresolved forwarded argument")
		}
	}
}

func TestSpecializationOracle(t *testing.T) {
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", "linux")
	for arch, bits := range map[string]int{"amd64": 64, "386": 32} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			names := []string{"Mixed", "SameWidth", "At[Words,Word]", "Find[Words,Word]", "Lookup[map[Flag]Word,Flag,Word]", "Lookup[Counts,Flag,Count]"}
			roots, err := core.LoadRoots(specializationFixture, ".", names)
			if err != nil {
				t.Fatal(err)
			}
			cmd := exec.Command("go", "test", "-v", "-count=1", "-run", "^TestNative$", ".")
			cmd.Dir = specializationFixture
			raw, err := cmd.CombinedOutput()
			if err != nil {
				t.Fatalf("%v: %s", err, raw)
			}
			count := 0
			for line := range bytes.SplitSeq(raw, []byte("\n")) {
				if !bytes.HasPrefix(line, []byte("oracle ")) {
					continue
				}
				var width int
				var x, y uint64
				var want [6]uint64
				var present [2]bool
				if _, err := fmt.Sscan(string(line[7:]), &width, &x, &y, &want[0], &want[1], &want[2], &want[3], &want[4], &present[0], &want[5], &present[1]); err != nil || width != bits {
					t.Fatalf("%s: %v", line, err)
				}
				xs := core.Value{Slice: []uint64{y, x, y}}
				inputs := [][]core.Value{fields(x, y).Fields, fields(x, y%256).Fields, {xs, {Word: 1}}, {xs, {Word: x}}}
				for _, val := range []uint64{y, y << 32} {
					inputs = append(inputs, []core.Value{{Word: 1}, {}, fields(0, 0, 1, val), fields(0, 0, 0, 0), {Word: x % 2}})
				}
				for i, p := range roots {
					got, err := core.Eval(p, inputs[i])
					if p.Bits != bits || err != nil || len(got) == 0 || got[0].Word != want[i] || i >= 4 && (len(got) != 4 || (got[1].Word == 1) != present[i-4]) {
						t.Fatalf("%s %s: got %+v %v", names[i], line, got, err)
					}
				}
				count++
			}
			if count != 20 {
				t.Fatalf("got %d observations", count)
			}
		})
	}
}

func TestSpecializedMapUpdate(t *testing.T) {
	t.Setenv("GOWORK", "off")
	p := evalLoad(t, specializationFixture, ".", "Increment[Flag,Word]")
	args := []core.Value{{Word: 1}, {}, fields(1, 65535, 0, 0), fields(0, 0, 0, 0), {}}
	got, err := core.Eval(p, args)
	if err != nil || len(got) != 2 || got[0].Fields[0].Word != 1 || got[0].Fields[1].Word != 0 {
		t.Fatalf("narrow wrap: %v %v", got, err)
	}
	rec := p.Records[p.Inputs[2]]
	rec.Fields[1].Type = "uint64"
	if err := core.Validate(p); err == nil {
		t.Fatal("accepted mismatched payload width")
	}
}

func TestSpecializedMapDiscovery(t *testing.T) {
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			report, err := core.Discover(specializationFixture, ".")
			if err != nil || len(report.Packages) != 1 {
				t.Fatalf("discovery: %+v %v", report, err)
			}
			got := map[string]core.DiscoveredSymbol{}
			for _, s := range report.Packages[0].Symbols {
				got[s.Selector] = s
			}
			if b := got["Narrow"].Blocker; b == nil || b.Code != "unsupported_type_parameters" {
				t.Fatalf("invalid default: %+v", b)
			}
			for _, name := range []string{"Generic", "Plain"} {
				if s := got[name]; s.Status != "candidate" || !s.MemoryPair {
					t.Fatalf("%s: %+v", name, s.Blocker)
				}
			}
			for _, name := range []string{"Generic", "Plain", "Generic[uint16]", "Narrow[uint16]"} {
				p := evalLoad(t, specializationFixture, ".", name)
				if _, err := core.Render(p, "auto"); err != nil {
					t.Fatal(err)
				}
				for _, present := range []uint64{0, 1} {
					out, err := core.Eval(p, []core.Value{{Word: 1}, {}, fields(0, 0, present, 42), fields(0, 0, 0, 0)})
					if err != nil || len(out) != 3 || out[0].Word != present*42 {
						t.Fatalf("%s: %v %v", name, out, err)
					}
				}
			}
		})
	}
}
