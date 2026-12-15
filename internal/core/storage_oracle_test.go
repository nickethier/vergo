package core_test

import (
	"encoding/json"
	"fmt"
	"os/exec"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

const storageFixture = "../../testdata/conformance/m17_storage"

type storageView struct {
	Data, Spare    []uint64
	Origin, Offset uint64
}

func (w storageView) lean() string {
	return fmt.Sprintf("⟨%s, %s, %d, %d⟩", leanNatList(w.Data), leanNatList(w.Spare), w.Origin, w.Offset)
}

type storageRow struct {
	Name string
	Out  storageView
	In   []storageView
}

func TestStorageOracle(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			cmd := exec.Command("go", "test", "-count=1", "-run", "^TestNativeStorage$", "-v", ".")
			cmd.Dir = storageFixture
			data, err := cmd.CombinedOutput()
			if err != nil {
				t.Fatalf("%v: %s", err, data)
			}
			rows := map[string][]storageRow{}
			for line := range strings.SplitSeq(string(data), "\n") {
				if raw, ok := strings.CutPrefix(line, fmt.Sprintf("storage/%d ", bits)); ok {
					var r storageRow
					if err := json.Unmarshal([]byte(raw), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			for name, want := range map[string]int{"Pgids.Merge": 9, "Grow": 6, "Shift": 6, "Spare": 6} {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, storageFixture, ".", name)
					if p.Bits != bits || len(rows[name]) != want {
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
							t.Fatalf("%v: %.1600s", err, out)
						}
					}
				})
			}
		})
	}
}

func (r storageRow) check(t *testing.T, p *core.Program, probes *strings.Builder) {
	t.Helper()
	var args []core.Value
	var terms []string
	for _, in := range r.In {
		buf := make([]uint64, len(in.Data)+len(in.Spare))
		copy(buf, in.Data)
		copy(buf[len(in.Data):], in.Spare)
		args = append(args, core.Value{Slice: buf[:len(in.Data)]})
		terms = append(terms, in.lean())
	}
	got, err := core.Eval(p, args)
	if err != nil || len(got) != 1 {
		t.Fatalf("%v: %v %v", terms, got, err)
	}
	v, want := got[0], r.Out
	if !slices.Equal(v.Slice, want.Data) || !slices.Equal(v.Slice[len(v.Slice):cap(v.Slice)], want.Spare) ||
		v.Word != want.Origin || len(v.Fields) != 1 || v.Fields[0].Word != want.Offset {
		t.Fatalf("%v: got %+v cap=%d want %+v", terms, v, cap(v.Slice), want)
	}
	// The Go runtime is free to round the grown capacity. Instantiate the
	// surplus with the observed tail for this one growth operation.
	surplus := 0
	if r.Name == "Grow" {
		surplus = len(want.Spare)
	}
	for _, fn := range []string{"implementation", "interpreted"} {
		fmt.Fprintf(probes, "\n#guard %s (fun _ _ => %d) %s == some %s\n", fn, surplus, strings.Join(terms, " "), want.lean())
	}
}
