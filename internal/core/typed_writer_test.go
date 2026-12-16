package core_test

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const typedWriterFixture = "../../testdata/conformance/m32_collections"

type writerObservation struct {
	Name          string
	Index         int
	Value         uint64
	Before, After []uint64
	Read          uint64
	Panic         bool
}

// Instantiate the conformance probes themselves so that native Go and
// extraction exercise the same defined collection and element types.
func TestTypedWriterOracle(t *testing.T) {
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", "linux")
	for _, typ := range []string{"int8", "int16", "int32", "int64", "int", "uint8", "uint16", "uint32", "uint64", "uint", "uintptr"} {
		t.Run(typ, func(t *testing.T) {
			dir := t.TempDir()
			for _, file := range []string{"go.mod", "probes.go", "native_test.go"} {
				data, err := os.ReadFile(filepath.Join(typedWriterFixture, file))
				if err != nil {
					t.Fatal(err)
				}
				data = bytes.Replace(data, []byte("type Sample int16"), []byte("type Sample "+typ), 1)
				if err := os.WriteFile(filepath.Join(dir, file), data, 0600); err != nil {
					t.Fatal(err)
				}
			}
			for _, arch := range []string{"386", "amd64"} {
				t.Run(arch, func(t *testing.T) {
					t.Setenv("GOARCH", arch)
					rows := nativeWriterRows(t, dir)
					for _, name := range []string{"Replace", "Share"} {
						t.Run(name, func(t *testing.T) {
							p := evalLoad(t, dir, ".", name)
							restored, model := replayModel(t, p)
							if p.Inputs[2] != typ {
								t.Fatalf("wanted %s, got %v", typ, p.Inputs)
							}
							if len(rows[name]) != 4 {
								t.Fatal("missing observations")
							}
							var probes strings.Builder
							for _, row := range rows[name] {
								row.check(t, p, restored, typ, &probes)
							}
							checkOracleLean(t, model, probes.String())
						})
					}
				})
			}
		})
	}
}

func nativeWriterRows(t *testing.T, dir string) map[string][]writerObservation {
	t.Helper()
	cmd := exec.Command("go", "test", "-count=1", "-v", ".")
	cmd.Dir = dir
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("%v %s", err, out)
	}
	rows := map[string][]writerObservation{}
	for line := range bytes.SplitSeq(out, []byte("\n")) {
		if data, ok := bytes.CutPrefix(line, []byte("collection: ")); ok {
			var row writerObservation
			if err := json.Unmarshal(data, &row); err != nil {
				t.Fatal(err)
			}
			rows[row.Name] = append(rows[row.Name], row)
		}
	}
	return rows
}

func (r writerObservation) check(t *testing.T, p, restored *core.Program, typ string, probes *strings.Builder) {
	t.Helper()
	literal := func(x uint64) string {
		if strings.HasPrefix(typ, "int") {
			return fmt.Sprint(int64(x))
		}
		return fmt.Sprint(x)
	}
	pair := func(xs []uint64) string { return "[" + literal(xs[0]) + "," + literal(xs[1]) + "]" }
	input := fmt.Sprintf("[3,7] (%d) (%s)", r.Index, literal(r.Value))
	legacy := p.Writable && typ == "uint64"
	result := ".panic"
	if legacy {
		result = "none"
	}
	if !p.Writable {
		input = "#v" + input
	}
	var want []core.Value
	if !r.Panic {
		want = []core.Value{{Word: r.Read, Slice: r.Before}, {Slice: r.After}}
		if p.Writable {
			ctor := ".done"
			if legacy {
				ctor = "some"
			}
			result = fmt.Sprintf("%s (%s,%s)", ctor, literal(r.Read), pair(r.After))
		} else {
			result = fmt.Sprintf(".done (#v%s,#v%s)", pair(r.Before), pair(r.After))
		}
	}
	for _, program := range []*core.Program{p, restored} {
		args := []core.Value{{Slice: []uint64{3, 7}}, {Word: uint64(r.Index)}, {Word: r.Value}}
		got, err := core.Eval(program, args)
		if !slices.Equal(args[0].Slice, []uint64{3, 7}) || !reflect.DeepEqual(got, want) || r.Panic && !errors.Is(err, core.ErrInvalid) || !r.Panic && err != nil {
			t.Fatalf("%s: got %v %v, want %v", input, got, err, result)
		}
	}
	oracleExample(probes, input, result)
}

func TestTypedWriterBoundary(t *testing.T) {
	p := evalLoad(t, typedWriterFixture, ".", "Share")
	for _, xs := range [][]uint64{nil, {}, {1}} {
		outcome, err := core.Execute(p, []core.Value{{Slice: xs}, {Word: uint64(len(xs))}, {}})
		if err != nil || outcome.Status != core.Panicked || !errors.Is(outcome.Cause, core.ErrBounds) {
			t.Fatalf("bounds %v: %+v %v", xs, outcome, err)
		}
	}
	if _, err := core.Execute(p, []core.Value{{Slice: []uint64{65535}}, {}, {}}); !errors.Is(err, core.ErrInvalid) {
		t.Fatal("accepted non-sign-extended int16")
	}
	for name, mutate := range map[string]func(*core.Program){
		"wrong state":    func(q *core.Program) { q.Results[1] = "[]uint16" },
		"stale read":     func(q *core.Program) { q.Entry.Checks[2].Args[0] = q.Entry.Checks[0].Args[0] },
		"lost store":     func(q *core.Program) { q.Entry.Values[1] = q.Entry.Checks[0].Args[0] },
		"missing bounds": func(q *core.Program) { q.Entry.Checks = q.Entry.Checks[1:] },
	} {
		q, _ := replayModel(t, p)
		mutate(q)
		if core.Validate(q) == nil {
			t.Errorf("accepted %s", name)
		}
	}
}
