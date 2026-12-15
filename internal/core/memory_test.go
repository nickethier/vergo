package core_test

import (
	"encoding/json"
	"errors"
	"fmt"
	"os/exec"
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

const memoryFixture = "../../testdata/conformance/m16_memory"

type pairRow struct {
	Name          string
	A, B          uint64
	Before, After []uint64
	Same, Panic   bool
	N             uint64
}

func TestMemoryOracle(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			cmd := exec.Command("go", "test", "-run", "^TestNativeMemory$", "-v", "-count=1", ".")
			cmd.Dir = memoryFixture
			data, err := cmd.CombinedOutput()
			if err != nil {
				t.Fatalf("%v: %s", err, data)
			}
			rows := map[string][]pairRow{}
			for line := range strings.SplitSeq(string(data), "\n") {
				if raw, ok := strings.CutPrefix(line, fmt.Sprintf("pair/%d ", bits)); ok {
					var r pairRow
					if err := json.Unmarshal([]byte(raw), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			for _, name := range []string{"Meta.Copy", "Cell.CopyField", "Same", "Update"} {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, memoryFixture, ".", name)
					if p.Bits != bits || len(rows[name]) != 12 {
						t.Fatalf("width %d, %d observations", p.Bits, len(rows[name]))
					}
					var probes strings.Builder
					for _, r := range rows[name] {
						r.check(t, p, &probes)
					}
					if _, err := exec.LookPath("lean"); err == nil {
						model, err := core.Render(p, "auto")
						if err != nil {
							t.Fatal(err)
						}
						if _, out, err := check.Run(model + probes.String() + pageOracleAudit); err != nil {
							t.Fatalf("%v: %.1400s", err, out)
						}
					}
				})
			}
		})
	}
}

func (r pairRow) snapshot(a []uint64) (core.Value, string) {
	if r.Name == "Meta.Copy" {
		return core.Value{Fields: []core.Value{{Word: a[1]}, fields(a[0], 42), {Word: a[0]}}}, fmt.Sprintf("⟨%d, ⟨%d, 42⟩, %d⟩", a[1], a[0], a[0])
	}
	return fields(a[0], a[1]), fmt.Sprintf("⟨%d, %d⟩", a[0], a[1])
}

func (r pairRow) check(t *testing.T, p *core.Program, probes *strings.Builder) {
	t.Helper()
	a, x := r.snapshot(r.Before)
	b, y := r.snapshot(r.Before[2:])
	args := []core.Value{{Word: r.A}, {Word: r.B}, a, b}
	input := fmt.Sprintf("%d %d %s %s", r.A, r.B, x, y)
	if r.Name == "Update" {
		args = append(args, core.Value{Word: 3})
		input += " 3"
	}
	got, err := core.Eval(p, args)
	output := ".panic"
	if r.Panic {
		if got != nil || !errors.Is(err, core.ErrPanic) {
			t.Fatalf("%s: expected panic, got %v, %v", input, got, err)
		}
	} else {
		u, left := r.snapshot(r.After)
		v, right := r.snapshot(r.After[2:])
		want := []core.Value{u, v}
		output = fmt.Sprintf(".done (%s, %s)", left, right)
		var flag core.Value
		if r.Same {
			flag.Word = 1
		}
		switch r.Name {
		case "Update":
			want = []core.Value{flag, {Word: r.N}, u, v}
			output = fmt.Sprintf("(%t, %d, %s, %s)", r.Same, r.N, left, right)
		case "Same":
			want = []core.Value{flag, u, v}
			output = fmt.Sprintf("(%t, %s, %s)", r.Same, left, right)
		}
		if err != nil || !reflect.DeepEqual(got, want) {
			t.Fatalf("%s: got %+v %v want %s", input, got, err, output)
		}
	}
	if !r.Panic && r.Name == "Meta.Copy" {
		got[1].Fields[1].Fields[0].Word ^= 1
		if got[0].Fields[1].Fields[0].Word != r.Before[0] || a.Fields[1].Fields[0].Word != r.Before[0] {
			t.Fatal("snapshot aliases host storage")
		}
	}
	for _, f := range []string{"implementation", "interpreted"} {
		fmt.Fprintf(probes, "\nexample : %s %s = %s := by decide\n", f, input, output)
	}
}

func TestMemoryValidation(t *testing.T) {
	original := evalLoad(t, memoryFixture, ".", "Same")
	data, err := json.Marshal(original)
	if err != nil {
		t.Fatal(err)
	}
	for name, change := range map[string]func(*core.Program){
		"alias predicate": func(p *core.Program) { p.Entry.No.No.Cond.Op = "!=" },
		"missing state":   func(p *core.Program) { p.Results = p.Results[:2] },
		"identity width":  func(p *core.Program) { p.Inputs[0] = "uint64" },
		"divergent alias": func(p *core.Program) { p.Entry.No.No.Yes.Values[2].ID = 3 },
		"nil overwrite":   func(p *core.Program) { p.Entry.Yes.No.Values[1].ID = 3 },
		"nil read":        func(p *core.Program) { p.Entry.Yes.No.Values[2].ID = 2 },
		"invalid panic":   func(p *core.Program) { p.Entry.No.No.No = &core.Node{Kind: "panic"} },
		"mixed boundary":  func(p *core.Program) { p.WritableReceiver = true },
		"identity leak":   func(p *core.Program) { p.Entry.No.No.No.Values[0] = p.Entry.Cond },
	} {
		t.Run(name, func(t *testing.T) {
			var p core.Program
			if err := json.Unmarshal(data, &p); err != nil {
				t.Fatal(err)
			}
			if err := core.Validate(&p); err != nil {
				t.Fatal(err)
			}
			change(&p)
			if core.Validate(&p) == nil {
				t.Fatal("accepted malformed memory IR")
			}
		})
	}
}
