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

const mapsFixture = "../../testdata/conformance/m18_maps"

type mapRow struct {
	Name          string
	A, B          uint64
	Key           bool
	Before, After [2][4]uint64
	N             uint64
	Found, Panic  bool
}

func TestMapsOracle(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for arch, bits := range map[string]int{"amd64": 64, "386": 32} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			cmd := exec.Command("go", "test", "-run", "^TestNativeMaps$", "-v", "-count=1", ".")
			cmd.Dir = mapsFixture
			data, err := cmd.CombinedOutput()
			if err != nil {
				t.Fatalf("%v: %s", err, data)
			}
			rows := map[string][]mapRow{}
			for line := range strings.SplitSeq(string(data), "\n") {
				if raw, ok := strings.CutPrefix(line, fmt.Sprintf("map/%d ", bits)); ok {
					var r mapRow
					if err := json.Unmarshal([]byte(raw), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			for _, name := range []string{"Increment", "Observe", "Remove"} {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, mapsFixture, ".", name)
					if len(rows[name]) != 20 || p.Bits != bits {
						t.Fatal("unexpected native sample size or width")
					}
					var examples strings.Builder
					for _, r := range rows[name] {
						r.compare(t, p, &examples)
					}
					if _, err := exec.LookPath("lean"); err == nil {
						model, err := core.Render(p, "auto")
						if err != nil {
							t.Fatal(err)
						}
						if _, out, err := check.Run(model + examples.String() + pageOracleAudit); err != nil {
							t.Fatalf("%v: %.1200s", err, out)
						}
					}
				})
			}
		})
	}
}

func (r mapRow) compare(t *testing.T, p *core.Program, examples *strings.Builder) {
	t.Helper()
	bit := func(b bool) uint64 {
		if b {
			return 1
		}
		return 0
	}
	snapshot := func(s [4]uint64) string { return fmt.Sprintf("⟨%t,%d,%t,%d⟩", s[0] != 0, s[1], s[2] != 0, s[3]) }
	args := []core.Value{{Word: r.A}, {Word: r.B}, fields(r.Before[0][:]...), fields(r.Before[1][:]...), {Word: bit(r.Key)}}
	input := fmt.Sprintf("%d %d %s %s %t", r.A, r.B, snapshot(r.Before[0]), snapshot(r.Before[1]), r.Key)
	got, err := core.Eval(p, args)
	out := ".panic"
	if r.Panic {
		if got != nil || !errors.Is(err, core.ErrPanic) {
			t.Fatalf("%s: expected panic, got %v %v", input, got, err)
		}
	} else {
		want := []core.Value{fields(r.After[0][:]...), fields(r.After[1][:]...)}
		x, y := snapshot(r.After[0]), snapshot(r.After[1])
		out = fmt.Sprintf(".done (%s,%s)", x, y)
		if r.Name != "Increment" {
			want = append([]core.Value{{Word: r.N}, {Word: bit(r.Found)}}, want...)
			out = fmt.Sprintf("(%d,%t,%s,%s)", r.N, r.Found, x, y)
		}
		if err != nil || !reflect.DeepEqual(got, want) {
			t.Fatalf("%s: got %+v %v want %s", input, got, err, out)
		}
	}
	for _, f := range []string{"implementation", "interpreted"} {
		fmt.Fprintf(examples, "\nexample : %s %s = %s := by decide\n", f, input, out)
	}
}

func TestMapsValidation(t *testing.T) {
	p := evalLoad(t, mapsFixture, ".", "Observe")
	p.Records[p.Inputs[2]].Fields[0].Name = "HasTrueInstead"
	if core.Validate(p) == nil {
		t.Fatal("accepted changed presence layout")
	}
}
