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
	mapOracle(t, mapsFixture, []string{"Increment", "Observe", "Remove"}, compareMaps)
}

func TestFailureOracle(t *testing.T) {
	mapOracle(t, "../../testdata/conformance/m26_failure", []string{"Risky", "LateWrite"}, compareFailure)
}

func mapOracle(t *testing.T, fixture string, names []string, compare func(*testing.T, *core.Program, []mapRow)) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for arch, bits := range map[string]int{"amd64": 64, "386": 32} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			cmd := exec.Command("go", "test", "-run", "^TestNativeMaps$", "-v", "-count=1", ".")
			cmd.Dir = fixture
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
			for _, name := range names {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, fixture, ".", name)
					if len(rows[name]) != 20 || p.Bits != bits {
						t.Fatal("unexpected native sample size or width")
					}
					compare(t, p, rows[name])
				})
			}
		})
	}
}

func compareMaps(t *testing.T, p *core.Program, rows []mapRow) {
	var examples strings.Builder
	for _, r := range rows {
		r.compare(t, p, &examples)
	}
	_, model := replayModel(t, p)
	checkOracleLean(t, model, examples.String())
}

func (r mapRow) compare(t *testing.T, p *core.Program, examples *strings.Builder) {
	t.Helper()
	args := []core.Value{{Word: r.A}, {Word: r.B}, fields(r.Before[0][:]...), fields(r.Before[1][:]...), {Word: bitWord(r.Key)}}
	input := fmt.Sprintf("%d %d %s %s %t", r.A, r.B, mapSnapshot(r.Before[0]), mapSnapshot(r.Before[1]), r.Key)
	got, err := core.Eval(p, args)
	out := ".panic"
	if r.Panic {
		if got != nil || !errors.Is(err, core.ErrPanic) {
			t.Fatalf("%s: expected panic, got %v %v", input, got, err)
		}
	} else {
		want := []core.Value{fields(r.After[0][:]...), fields(r.After[1][:]...)}
		x, y := mapSnapshot(r.After[0]), mapSnapshot(r.After[1])
		out = fmt.Sprintf(".done (%s,%s)", x, y)
		if r.Name != "Increment" {
			want = append([]core.Value{{Word: r.N}, {Word: bitWord(r.Found)}}, want...)
			out = fmt.Sprintf("(%d,%t,%s,%s)", r.N, r.Found, x, y)
		}
		if err != nil || !reflect.DeepEqual(got, want) {
			t.Fatalf("%s: got %+v %v want %s", input, got, err, out)
		}
	}
	oracleExample(examples, input, out)
}

func TestMapsValidation(t *testing.T) {
	p := evalLoad(t, mapsFixture, ".", "Observe")
	p.Records[p.Inputs[2]].Fields[0].Name = "HasTrueInstead"
	if core.Validate(p) == nil {
		t.Fatal("accepted changed presence layout")
	}
}

func mapSnapshot(s [4]uint64) string {
	return fmt.Sprintf("⟨%t,%d,%t,%d⟩", s[0] != 0, s[1], s[2] != 0, s[3])
}

func compareFailure(t *testing.T, p *core.Program, rows []mapRow) {
	restored, model := replayModel(t, p)
	var probes strings.Builder
	for _, r := range rows {
		args := []core.Value{{Word: r.A}, {Word: r.B}, fields(r.Before[0][:]...), fields(r.Before[1][:]...), {Word: bitWord(r.Key)}}
		input := fmt.Sprintf("%d %d %s %s ", r.A, r.B, mapSnapshot(r.Before[0]), mapSnapshot(r.Before[1]))
		if r.Name == "Risky" {
			input += fmt.Sprint(bitWord(r.Key))
		} else {
			input += fmt.Sprint(r.Key)
		}
		state := []core.Value{fields(r.After[0][:]...), fields(r.After[1][:]...)}
		output := fmt.Sprintf("%s,%s", mapSnapshot(r.After[0]), mapSnapshot(r.After[1]))
		want := core.Outcome{Status: core.Returned, PostState: state}
		if r.Panic {
			want.Status = core.Panicked
			want.Cause = core.ErrPanic
			if r.Name == "Risky" && r.A != 0 {
				want.Cause = core.ErrDivideByZero
			}
			output = ".panic (" + output + ")"
		} else {
			want.Results = []core.Value{}
			if r.Name == "Risky" {
				want.Results = []core.Value{{Word: r.N}}
				output = fmt.Sprintf("%d,%s", r.N, output)
			}
			output = ".done (" + output + ")"
		}
		for _, q := range []*core.Program{p, restored} {
			got, err := core.Execute(q, args)
			if err != nil || !reflect.DeepEqual(got, want) {
				t.Fatalf("%s got %+v %v want %+v", input, got, err, want)
			}
			flat, err := core.Eval(q, args)
			if err != want.Cause || r.Panic && flat != nil || !r.Panic && !reflect.DeepEqual(flat, append(want.Results, state...)) {
				t.Fatalf("%s legacy result %+v %v", input, flat, err)
			}
		}
		oracleExample(&probes, input, output)
	}
	if checkOracleLean(t, model, probes.String()) && p.Function == "Risky" {
		// Erase a committed store only in the executable failure continuation.
		bad := strings.Replace(model, "(.panic ((GoRecords.«BoolCounts».mk x2.«f_HasFalse» x2.«f_FalseCount» true 1), x3))", "(.panic (x2, x3))", 1)
		if bad == model {
			t.Fatal("missing failure continuation")
		}
		if _, out, err := check.Run(bad + pageOracleAudit); err == nil || !strings.Contains(out, "tactic 'rfl' failed") && !strings.Contains(out, "unsolved goals") {
			t.Fatalf("lost update must fail agreement: %v %.800s", err, out)
		}
	}
}

func TestFailureValidation(t *testing.T) {
	p := evalLoad(t, compositionFixture, ".", "Risky")
	for name, mutate := range map[string]func(*core.Program){
		"missing":            func(q *core.Program) { q.Entry.No.Yes.OnFailure = nil },
		"forged nil":         func(q *core.Program) { q.Entry.Yes.Yes.Values[0] = q.Entry.Yes.Yes.Values[1] },
		"inconsistent alias": func(q *core.Program) { q.Entry.No.No.Yes.OnFailure[0][1] = q.Entry.Yes.Yes.Values[1] },
		"late result":        func(q *core.Program) { n := q.Entry.No.Yes; n.OnFailure[0][0].Args[3] = n.Checks[0] },
		"lost convention":    func(q *core.Program) { q.FailureState = false },
	} {
		t.Run(name, func(t *testing.T) {
			q, _ := replayModel(t, p)
			mutate(q)
			if core.Validate(q) == nil {
				t.Fatal("accepted invalid panic state")
			}
		})
	}
}

func TestFailureOrder(t *testing.T) {
	enterProbeModule(t, `package probe
 func divide(d uint64) uint64 { return 8/d }
 func ordered(m map[bool]uint64, a, b uint64) {
 m[true]=1
 m[true]=divide(a)
 _=divide(b)
 m[true]=9
 }`)
	p := evalLoad(t, ".", ".", "ordered")
	q, model := replayModel(t, p)
	var probes strings.Builder
	for _, tc := range []struct{ a, b, n uint64 }{{0, 0, 1}, {2, 0, 4}, {2, 1, 9}} {
		args := []core.Value{{Word: 1}, {Word: 1}, fields(0, 0, 0, 0), fields(0, 0, 0, 0), {Word: tc.a}, {Word: tc.b}}
		state := fields(0, 0, 1, tc.n)
		status, tag := core.Panicked, ".panic"
		if tc.b != 0 {
			status, tag = core.Returned, ".done"
		}
		for _, prog := range []*core.Program{p, q} {
			got, err := core.Execute(prog, args)
			if err != nil || got.Status != status || !reflect.DeepEqual(got.PostState, []core.Value{state, state}) {
				t.Fatalf("%v: got %+v %v", tc, got, err)
			}
			got.PostState[0].Fields[3].Word = 0
			if got.PostState[1].Fields[3].Word != tc.n {
				t.Fatal("aliased result storage")
			}
		}
		input := fmt.Sprintf("1 1 ⟨false,0,false,0⟩ ⟨false,0,false,0⟩ %d %d", tc.a, tc.b)
		oracleExample(&probes, input, fmt.Sprintf("%s (⟨false,0,true,%d⟩,⟨false,0,true,%d⟩)", tag, tc.n, tc.n))
	}
	checkOracleLean(t, model, probes.String())
}
