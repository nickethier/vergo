package core_test

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os/exec"
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

// Rows come from a separately compiled Go process. Each layout has an
// initial value, a post-increment value and a post-setter value.
func TestUpdateOracle(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			cmd := exec.Command("go", "test", "-count=1", "-run", "^TestNativeUpdates$", "-v", ".")
			cmd.Dir = pageOracleFixture
			raw, err := cmd.CombinedOutput()
			if err != nil {
				t.Fatalf("%v: %s", err, raw)
			}
			var rows [][6][4]uint64
			for line := range bytes.SplitSeq(raw, []byte("\n")) {
				if data, ok := bytes.CutPrefix(line, []byte(fmt.Sprintf("updates/%d/: ", bits))); ok {
					if err := json.Unmarshal(data, &rows); err != nil {
						t.Fatal(err)
					}
				}
			}
			if len(rows) != 52 {
				t.Fatalf("unexpected observations: %d", len(rows))
			}
			for layout, name := range []string{"Parcel", "RotatedParcel"} {
				for step, method := range []string{"Advance", "SetMark"} {
					t.Run(name+"."+method, func(t *testing.T) {
						p, err := core.Load(pageOracleFixture, ".", name+"."+method)
						if err != nil {
							t.Fatal(err)
						}
						if p.Bits != bits {
							t.Fatalf("wrong width %d", p.Bits)
						}
						var probes strings.Builder
						fmt.Fprintln(&probes, "\n#eval show IO Unit from do")
						for i, row := range rows {
							k := layout*3 + step
							before, after := row[k], row[k+1]
							args := []core.Value{fields(before[:]...)}
							literal := (pageOracleCase{fields: before}).leanLiteral()
							if step == 1 {
								v := uint64(i * 137)
								if i == 1 {
									v = 65535
								}
								args = append(args, core.Value{Word: v})
								literal += fmt.Sprintf(" %d", v)
							}
							got, err := core.Eval(p, args)
							if err != nil || !reflect.DeepEqual(got, []core.Value{fields(after[:]...)}) {
								t.Fatalf("probe %d: got %+v want %v: %v", i, got, after, err)
							}
							for _, fn := range []string{"implementation", "interpreted"} {
								fmt.Fprintf(&probes, "  unless %s %s = %s do throw (IO.userError \"native mismatch %s %d\")\n", fn, literal, (pageOracleCase{fields: after}).leanLiteral(), fn, i)
							}
						}
						if _, err := exec.LookPath("lean"); err != nil {
							t.Skip("Lean required for translation checks")
						}
						model, err := core.Render(p, "auto")
						if err != nil {
							t.Fatal(err)
						}
						if _, out, err := check.Run(model + probes.String() + pageOracleAudit); err != nil {
							t.Fatalf("%v: %.900s", err, out)
						}
						if layout == 0 && step == 0 {
							checkSwappedUpdates(t, model, probes.String(), "«f_Stamp»", "«f_Mark»")
						}
					})
				}
			}
		})
	}
}

func checkSwappedUpdates(t *testing.T, model, probes, first, second string) {
	t.Helper()
	const marker = "-- Agreement certificate"
	direct, quoted, ok := strings.Cut(model, marker)
	if !ok {
		t.Fatal("missing agreement")
	}
	swap := func(s string) string {
		for _, field := range []string{first, second} {
			if strings.Count(s, field) != 1 {
				t.Fatalf("unexpected projection %s: %.800s", field, s)
			}
		}
		return strings.NewReplacer(first, second, second, first).Replace(s)
	}
	bad := marker + swap(quoted)
	if _, out, err := check.Run(direct + bad + pageOracleAudit); err == nil || !strings.Contains(out, "tactic 'rfl' failed") {
		t.Fatalf("expected agreement failure: %v %.800s", err, out)
	}
	prefix, body, ok := strings.Cut(direct, "def implementation")
	if !ok {
		t.Fatal("missing implementation")
	}
	shared := prefix + "def implementation" + swap(body) + bad
	if _, out, err := check.Run(shared + pageOracleAudit); err != nil {
		t.Fatalf("shared mutation lost agreement: %v %.800s", err, out)
	}
	if _, out, err := check.Run(shared + probes + pageOracleAudit); err == nil || !strings.Contains(out, "native mismatch") {
		t.Fatalf("shared swap escaped native checks: %v %.800s", err, out)
	}
}
