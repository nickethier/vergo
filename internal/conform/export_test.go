package conform

import (
	"bytes"
	"go/format"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

func TestRegressionTest(t *testing.T) {
	dir, m := traceFixture(t)
	const id = "case\n// must stay out of source"
	digest := strings.Repeat("ab", 32)
	records := []Record{
		{Case: Case{Version, id, []string{"100", "70"}}, Lean: Observation{Version: Version, ID: id, Status: core.Returned, Results: []string{"30", "true"}}},
		{Case: Case{Version, "reset", []string{"30"}}, Lean: Observation{Version: Version, ID: "reset", Status: core.Returned, Results: []string{"0"}}},
	}
	render := func(n int) ([]byte, error) {
		return RegressionTest("quota", "lean", digest, m.plans[:n], m.roots[:n], records[:n])
	}
	for _, n := range []int{1, 2} {
		src, err := render(n)
		if err != nil {
			t.Fatal(err)
		}
		formatted, err := format.Source(src)
		if err != nil || !bytes.Equal(formatted, src) || bytes.Contains(src, []byte("must stay out")) || !bytes.Contains(src, []byte(digest)) {
			t.Fatalf("bad regression: %s", src)
		}
		if n == 2 && !bytes.Contains(src, []byte("receiver = step1Result0")) {
			t.Fatalf("lost receiver: %s", src)
		}
		if err := os.WriteFile(filepath.Join(dir, "regression_test.go"), src, 0600); err != nil {
			t.Fatal(err)
		}
		if runtime.GOOS != "linux" || runtime.GOARCH != "amd64" {
			continue
		}
		cmd := exec.CommandContext(t.Context(), "go", "test", "-count=1", ".")
		cmd.Dir = dir
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("%s: %v\n%s", out, err, src)
		}
	}
	records[1].Case.Inputs[0] = "29"
	if _, err := render(2); err == nil {
		t.Fatal("accepted inconsistent state")
	}
	records[0].Lean.Results[0] = "3; panic(1)"
	if _, err := render(1); err == nil {
		t.Fatal("accepted injected source")
	}
	records[0].Lean.Status = core.Panicked
	records[0].Lean.Results = nil
	if _, err := render(1); err == nil {
		t.Fatal("accepted panic")
	}
}

func TestRegressionReceiverPostState(t *testing.T) {
	dir := t.TempDir()
	t.Setenv("GOOS", runtime.GOOS)
	t.Setenv("GOARCH", runtime.GOARCH)
	t.Setenv("GOWORK", "off")
	write := func(name, src string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, name), []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
	}
	write("go.mod", "module example.org/counter\n\ngo 1.26.0\n")
	const body = `package counter
 type Counter struct{ N uint64 }
 func (c *Counter) Add(n uint64) bool { c.N += n; return c.N > 0 }
 `
	write("counter.go", body)
	plan, p := nativeFixture(t, dir, "Counter.Add")
	record := Record{Case: Case{Version, "a", []string{"2", "3"}}, Go: Observation{Version: Version, ID: "a", Status: core.Returned, Results: []string{"true"}, PostState: []string{"5"}}}
	src, err := RegressionTest("counter", "go", strings.Repeat("01", 32), []Plan{plan}, []*core.Program{p}, []Record{record})
	if err != nil {
		t.Fatal(err)
	}
	write("counter_test.go", string(src))
	for _, bad := range []bool{false, true} {
		if bad {
			write("counter.go", strings.Replace(body, "+= n", "+= n+1", 1))
		}
		cmd := exec.CommandContext(t.Context(), "go", "test", "-count=1", ".")
		cmd.Dir = dir
		out, err := cmd.CombinedOutput()
		if (!bad && err != nil) || (bad && (err == nil || !bytes.Contains(out, []byte("receiver.N = 6, want 5")))) {
			t.Fatalf("bad=%t: %v\n%s\n%s", bad, err, out, src)
		}
	}
}

func TestRegressionScalarReceiver(t *testing.T) {
	dir := t.TempDir()
	t.Setenv("GOOS", runtime.GOOS)
	t.Setenv("GOARCH", runtime.GOARCH)
	t.Setenv("GOWORK", "off")
	write := func(name, src string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, name), []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
	}
	write("go.mod", "module example.org/level\n\ngo 1.26.0\n")
	const body = `package level
 type Level int8
 func (l Level) Up(n int8) Level { return l + Level(n) }
 `
	write("level.go", body)
	plan, p := nativeFixture(t, dir, "Level.Up")
	record := Record{Case: Case{Version, "a", []string{"-3", "5"}}, Go: Observation{Version: Version, ID: "a", Status: core.Returned, Results: []string{"2"}}}
	src, err := RegressionTest("level", "go", strings.Repeat("01", 32), []Plan{plan}, []*core.Program{p}, []Record{record})
	if err != nil {
		t.Fatal(err)
	}
	write("level_test.go", string(src))
	for _, bad := range []bool{false, true} {
		if bad {
			write("level.go", strings.Replace(body, "l + ", "l - ", 1))
		}
		cmd := exec.CommandContext(t.Context(), "go", "test", "-count=1", ".")
		cmd.Dir = dir
		out, err := cmd.CombinedOutput()
		if bad != (err != nil) || bad && !bytes.Contains(out, []byte("= -8, want 2")) {
			t.Fatalf("bad=%t: %v\n%s\n%s", bad, err, out, src)
		}
	}
}

func TestRegressionErrorResult(t *testing.T) {
	dir := t.TempDir()
	t.Setenv("GOOS", runtime.GOOS)
	t.Setenv("GOARCH", runtime.GOARCH)
	t.Setenv("GOWORK", "off")
	write := func(name, src string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, name), []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
	}
	write("go.mod", "module example.org/half\n\ngo 1.26.0\n")
	const body = `package half

import "errors"

func Half(n uint64) (uint64, error) {
	if n%2 != 0 {
		return 0, errors.New("odd")
	}
	return n / 2, nil
}
`
	write("half.go", body)
	plan, p := nativeFixture(t, dir, "Half")
	if len(plan.Results) != 2 || !core.IsErrorFlag(plan.Results[1].Type) || plan.Results[1].Bits != 1 {
		t.Fatal(plan.Results)
	}
	if _, err := fields(p, "input", p.Results); err == nil {
		t.Fatal("accepted an error input")
	}
	record := Record{Case: Case{Version, "a", []string{"3"}}, Go: Observation{Version: Version, ID: "a", Status: core.Returned, Results: []string{"0", "true"}}}
	src, err := RegressionTest("half", "go", strings.Repeat("01", 32), []Plan{plan}, []*core.Program{p}, []Record{record})
	if err != nil {
		t.Fatal(err)
	}
	write("half_test.go", string(src))
	for _, bad := range []bool{false, true} {
		if bad {
			write("half.go", strings.Replace(body, `return 0, errors.New("odd")`, "_ = errors.New; return 0, nil", 1))
		}
		cmd := exec.CommandContext(t.Context(), "go", "test", "-count=1", ".")
		cmd.Dir = dir
		out, err := cmd.CombinedOutput()
		if (!bad && err != nil) || (bad && (err == nil || !bytes.Contains(out, []byte("(step1Result1 != nil) = false, want true")))) {
			t.Fatalf("bad=%t: %v\n%s\n%s", bad, err, out, src)
		}
	}
	record.Go.Results[1] = "nil"
	if _, err := RegressionTest("half", "go", strings.Repeat("01", 32), []Plan{plan}, []*core.Program{p}, []Record{record}); err == nil {
		t.Fatal("accepted a noncanonical error flag")
	}
}
