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

type oracleBucket struct{ Page, Sequence uint64 }
type oracleMeta struct {
	Root, Reserve oracleBucket
	ID            uint64
}
type metaRow struct {
	States [3]oracleMeta
	Input  oracleBucket
}

func (b oracleBucket) value() core.Value { return fields(b.Page, b.Sequence) }
func (b oracleBucket) literal() string   { return fmt.Sprintf("⟨%d, %d⟩", b.Page, b.Sequence) }

// Spell out each declaration order independently of the extracted schema.
func (m oracleMeta) encode(rotated bool) (core.Value, string) {
	root, reserve, id := m.Root.value(), m.Reserve.value(), core.Value{Word: m.ID}
	if rotated {
		return core.Value{Fields: []core.Value{id, reserve, root}}, fmt.Sprintf("⟨%d, %s, %s⟩", m.ID, m.Reserve.literal(), m.Root.literal())
	}
	return core.Value{Fields: []core.Value{root, id, reserve}}, fmt.Sprintf("⟨%s, %d, %s⟩", m.Root.literal(), m.ID, m.Reserve.literal())
}

func nativeMetadata(t *testing.T, bits int) []metaRow {
	t.Helper()
	cmd := exec.Command("go", "test", "-count=1", "-run", "^TestNativeMetadata$", "-v", ".")
	cmd.Dir = pageOracleFixture
	raw, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("%v: %s", err, raw)
	}
	var rows []metaRow
	prefix := []byte(fmt.Sprintf("nested/%d/ ", bits))
	for line := range bytes.SplitSeq(raw, []byte("\n")) {
		if data, ok := bytes.CutPrefix(line, prefix); ok {
			var row metaRow
			if err := json.Unmarshal(data, &row); err != nil {
				t.Fatal(err)
			}
			rows = append(rows, row)
		}
	}
	if len(rows) != 32 {
		t.Fatalf("expected 32 native cases, got %d", len(rows))
	}
	return rows
}

func TestMetadataOracle(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			rows := nativeMetadata(t, bits)
			for layout, name := range []string{"Metadata", "Reordered"} {
				for step, method := range []string{"Advance", "Replace"} {
					t.Run(name+"."+method, func(t *testing.T) {
						p, err := core.Load(pageOracleFixture, ".", name+"."+method)
						if err != nil {
							t.Fatal(err)
						}
						if p.Bits != bits {
							t.Fatalf("unexpected width %d", p.Bits)
						}
						var probes strings.Builder
						fmt.Fprintln(&probes, "\n#eval show IO Unit from do")
						for i, row := range rows {
							input, call := row.States[step].encode(layout == 1)
							want, result := row.States[step+1].encode(layout == 1)
							args := []core.Value{input}
							if step == 1 {
								args = append(args, row.Input.value())
								call += " " + row.Input.literal()
							}
							got, err := core.Eval(p, args)
							if err != nil || !reflect.DeepEqual(got, []core.Value{want}) {
								t.Fatalf("probe %d: got %+v want %+v: %v", i, got, want, err)
							}
							for _, fn := range []string{"implementation", "interpreted"} {
								fmt.Fprintf(&probes, "  unless %s %s = %s do throw (IO.userError \"native mismatch %s %d\")\n", fn, call, result, fn, i)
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
							t.Fatalf("%v: %.1200s", err, out)
						}
						if step == 0 {
							checkSwappedUpdates(t, model, probes.String(), "«f_Root»", "«f_Reserve»")
						}
					})
				}
			}
		})
	}
}
