package core_test

import (
	"bytes"
	"fmt"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"runtime"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/testutil"
)

type automaticFixture struct {
	name      string
	signature string
	inputs    [][2]uint64
	results   int
}

func TestAutomaticRenderer(t *testing.T) {
	if ^uint(0)>>63 == 0 {
		t.Skip("the native oracle requires 64-bit int")
	}
	t.Setenv("GOWORK", "off")
	const source = `package probe

func Pivot(a, b int) int { return int(uint(a+b) >> 1) }

func weavePair(a, b uint64) (uint64, uint64) { return a+b, a-b }

func Blend(a, b uint64) (uint64, uint64) {
	sum, diff := weavePair(b, a)
	return diff+1, sum-1
}
`
	dir := t.TempDir()
	for name, data := range map[string]string{"go.mod": testutil.GoMod("probe"), "probe.go": source} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	oracle := filepath.Join(dir, "oracle")
	if err := os.Mkdir(oracle, 0700); err != nil {
		t.Fatal(err)
	}
	for _, arch := range []struct {
		name string
		bits int
	}{{"386", 32}, {"amd64", 64}} {
		t.Run(arch.name, func(t *testing.T) {
			t.Setenv("GOOS", "linux")
			t.Setenv("GOARCH", arch.name)
			maxInt := (uint64(1) << (arch.bits - 1)) - 1
			const maxWord = math.MaxUint64
			fixtures := []automaticFixture{
				{
					"Pivot", "Int → Int → Int",
					[][2]uint64{{0, 0}, {2, 3}, {maxInt, 0}, {maxInt, 1}, {maxInt, maxInt}},
					1,
				},
				{
					"Blend", "BitVec 64 → BitVec 64 → BitVec 64 × BitVec 64",
					[][2]uint64{{0, 0}, {2, 7}, {7, 2}, {0, maxWord}, {maxWord, 1}, {maxWord, maxWord}},
					2,
				},
			}
			native := runAutomaticOracle(t, dir, fixtures)
			for _, fixture := range fixtures {
				t.Run(fixture.name, func(t *testing.T) {
					checkAutomaticFixture(t, dir, arch.bits, fixture, native[fixture.name])
				})
			}
		})
	}
}

func runAutomaticOracle(t *testing.T, dir string, fixtures []automaticFixture) map[string][][2]uint64 {
	t.Helper()
	var driver strings.Builder
	driver.WriteString("package main\nimport (\"fmt\"; \"probe\")\nfunc main() {\n")
	for _, fixture := range fixtures {
		for _, in := range fixture.inputs {
			fmt.Fprintf(&driver, "fmt.Println(probe.%s(%d, %d))\n", fixture.name, in[0], in[1])
		}
	}
	driver.WriteString("}\n")
	if err := os.WriteFile(filepath.Join(dir, "oracle", "main.go"), []byte(driver.String()), 0600); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("go", "run", "./oracle")
	// The native host evaluates nonnegative pivots. The maximum sum at
	// each width is 2^bits-2 so the unsigned shifted result is identical.
	// The 386 target is extracted and checked without requiring IA32 emulation.
	cmd.Env = append(os.Environ(), "GOOS="+runtime.GOOS, "GOARCH="+runtime.GOARCH)
	cmd.Dir = dir
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("native Go oracle: %v\n%s", err, out)
	}
	rows := bytes.NewReader(out)
	native := make(map[string][][2]uint64, len(fixtures))
	for _, fixture := range fixtures {
		for _, in := range fixture.inputs {
			var result [2]uint64
			dest := []any{&result[0], &result[1]}
			if _, err := fmt.Fscan(rows, dest[:fixture.results]...); err != nil {
				t.Fatalf("read native Go result for %s%v: %v", fixture.name, in, err)
			}
			native[fixture.name] = append(native[fixture.name], result)
		}
	}
	return native
}

func checkAutomaticFixture(t *testing.T, dir string, bits int, fixture automaticFixture, native [][2]uint64) {
	t.Helper()
	p := evalLoad(t, dir, ".", fixture.name)
	if p.Bits != bits || p.Step != nil {
		t.Fatalf("expected acyclic %d-bit IR, got bits=%d step=%v", bits, p.Bits, p.Step)
	}
	if fixture.name == "Blend" {
		checkAutomaticPairCall(t, p)
	}
	var cases strings.Builder
	for i, in := range fixture.inputs {
		first, second := native[i][0], native[i][1]
		want := []core.Value{{Word: first}}
		outcome := fmt.Sprintf("%d", first)
		if fixture.results == 2 {
			want = append(want, core.Value{Word: second})
			outcome = fmt.Sprintf("(%d, %d)", first, second)
		}
		got, err := core.Eval(p, []core.Value{{Word: in[0]}, {Word: in[1]}})
		if err != nil || !reflect.DeepEqual(got, want) {
			t.Fatalf("%s%v: IR returned %v (%v), native Go returned %v", fixture.name, in, got, err, want)
		}
		for _, fn := range []string{"implementation", "interpreted"} {
			fmt.Fprintf(&cases, "example : (%s : %s) %d %d = %s := by decide\n", fn, fixture.signature, in[0], in[1], outcome)
		}
	}
	t.Run("Lean", func(t *testing.T) {
		if _, err := exec.LookPath("lean"); err != nil {
			t.Skip("Lean unavailable")
		}
		model, err := core.Render(p, "auto")
		if err != nil {
			t.Fatal(err)
		}
		const audit = "\ntheorem checked : Agreement := validated\n#print axioms checked\n"
		if _, out, err := check.Run(model + "\n" + cases.String() + audit); err != nil {
			t.Fatalf("Lean replay: %v\n%.1800s", err, out)
		}
	})
}

func checkAutomaticPairCall(t *testing.T, p *core.Program) {
	t.Helper()
	if len(p.Callees) != 1 || len(p.Entry.Checks) != 1 {
		t.Fatal("expected a single direct call")
	}
	call := p.Entry.Checks[0]
	if call.Op != "call" || call.Type != "tuple" || call.ID != 0 || p.Callees[call.ID].Function != "weavePair" {
		t.Fatalf("expected a call to weavePair returning a tuple, got %+v", call)
	}
}
