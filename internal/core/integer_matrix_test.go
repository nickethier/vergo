package core

import (
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/testutil"
)

type matrixInput struct{ x, y uint64 }
type matrixProbe struct {
	name, x, y, results, body string
	inputs                    []matrixInput
}

// Compute boundaries independently of the IR type table.
func matrixBounds(typ string, bits int) (width, high, max uint64) {
	width = uint64(bits)
	if w, err := strconv.Atoi(strings.TrimPrefix(strings.TrimPrefix(typ, "u"), "int")); err == nil {
		width = uint64(w)
	}
	high = 1 << (width - 1)
	if strings.HasPrefix(typ, "int") {
		return width, -high, high - 1
	}
	return width, high, 2*high - 1
}

func integerProbes(bits int) []matrixProbe {
	types := strings.Fields("int8 int16 int32 int64 int uint8 uint16 uint32 uint64 uint uintptr")
	var probes []matrixProbe
	for i, typ := range types {
		w, high, max := matrixBounds(typ, bits)
		last := max
		if strings.HasPrefix(typ, "int") {
			last = ^uint64(0)
		}
		values := []matrixInput{{0, 0}, {1, 1}, {high, last}, {max, 1}, {last, 2}, {high, 3}, {1, high}, {max, max}}
		repeat := func(n int) string { return strings.Join(slices.Repeat([]string{typ}, n), ",") }
		var conversions []string
		for _, dest := range types {
			conversions = append(conversions, dest+"(x)")
		}
		probes = append(probes,
			matrixProbe{"Ops" + typ, typ, typ, repeat(12), "return +x,-x,^x,x+y,x-y,x*y,x&y,x|y,x^y,x&^y,min(x,y),max(x,y)", values},
			matrixProbe{"Compare" + typ, typ, typ, "bool,bool,bool,bool,bool,bool", "return x==y,x!=y,x<y,x<=y,x>y,x>=y", values},
			matrixProbe{"Update" + typ, typ, typ, repeat(4), "a,b,c,d:=x,x,x,x; a++; b--; c+=y; d&^=y; return a,b,c,d", values},
			matrixProbe{"Divide" + typ, typ, typ, repeat(2), "return x/y,x%y", values},
			matrixProbe{"Convert" + typ, typ, typ, strings.Join(types, ",") + "," + typ, "return " + strings.Join(conversions, ",") + "," + typ + "(int8(x))", values},
		)
		// Rotate the count type to cover every count width and signedness.
		count := types[(i+2)%len(types)]
		_, _, limit := matrixBounds(count, bits)
		counts := []matrixInput{{0, 0}, {high, 0}, {high, 1}, {1, w - 1}, {high, w - 1}, {high, w}, {high, w + 1}, {high, limit}}
		if strings.HasPrefix(count, "int") {
			counts = append(counts, matrixInput{1, ^uint64(0)})
		}
		probes = append(probes, matrixProbe{"Shift" + typ + count, typ, count, repeat(2), "return x<<y,x>>y", counts})
	}
	return probes
}

func matrixLiteral(word uint64, typ string) string {
	if strings.HasPrefix(typ, "int") {
		return fmt.Sprint(int64(word))
	}
	return fmt.Sprint(word)
}

// Compile and execute the actual target architecture once. The native driver
// prints one line of decimal words and booleans (or a recovered panic) per call.
func nativeMatrix(t *testing.T, probes []matrixProbe) ([]*Program, []string) {
	t.Helper()
	var source, driver strings.Builder
	source.WriteString(`package main
func run(f func()) {
 defer func(){ if recover()!=nil {println("panic")} }()
 f()
}
`)
	driver.WriteString("func main(){\n")
	var names []string
	calls := 0
	for _, p := range probes {
		names = append(names, p.name)
		fmt.Fprintf(&source, "func %s(x %s,y %s)(%s){%s}\n", p.name, p.x, p.y, p.results, p.body)
		for _, in := range p.inputs {
			fmt.Fprintf(&driver, "run(func(){println(%s(%s,%s))})\n", p.name, matrixLiteral(in.x, p.x), matrixLiteral(in.y, p.y))
			calls++
		}
	}
	dir := t.TempDir()
	for file, data := range map[string]string{"go.mod": testutil.GoMod("matrix"), "main.go": source.String() + driver.String() + "}\n"} {
		if err := os.WriteFile(filepath.Join(dir, file), []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	cmd := exec.Command("go", "run", ".")
	cmd.Dir = dir
	out, err := cmd.CombinedOutput()
	lines := strings.Split(strings.TrimSpace(string(out)), "\n")
	if err != nil || len(lines) != calls {
		t.Fatalf("native oracle: %v, %d/%d calls\n%.800s", err, len(lines), calls, out)
	}
	roots, err := LoadRoots(dir, ".", names)
	if err != nil {
		t.Fatal(err)
	}
	return roots, lines
}

func matrixIR(t *testing.T, p *Program, in matrixInput, want string) {
	t.Helper()
	got, err := Eval(p, []Value{{Word: in.x}, {Word: in.y}})
	if want == "panic" && (errors.Is(err, ErrNegativeShift) || errors.Is(err, ErrDivideByZero)) {
		return
	}
	var values []string
	for i, v := range got {
		if p.Results[i] == "bool" {
			values = append(values, fmt.Sprint(v.Word == 1))
		} else {
			values = append(values, matrixLiteral(v.Word, p.Results[i]))
		}
	}
	if err != nil || strings.Join(values, " ") != want {
		t.Fatalf("%s %+v: IR %v %v, Go %s", p.Function, in, values, err, want)
	}
}

func TestIntegerMatrix(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for _, platform := range []struct {
		arch string
		bits int
	}{{"amd64", 64}, {"386", 32}} {
		t.Run(platform.arch, func(t *testing.T) {
			t.Setenv("GOARCH", platform.arch)
			probes := integerProbes(platform.bits)
			roots, lines := nativeMatrix(t, probes)
			n := 0
			for i, p := range probes {
				if roots[i].Bits != platform.bits {
					t.Fatalf("unexpected width %d", roots[i].Bits)
				}
				data, err := json.Marshal(roots[i])
				if err != nil {
					t.Fatal(err)
				}
				var restored Program
				if err = json.Unmarshal(data, &restored); err != nil {
					t.Fatal(err)
				}
				fresh, err := Render(roots[i], "auto")
				if err != nil {
					t.Fatal(err)
				}
				if replay, err := Render(&restored, "auto"); err != nil || replay != fresh {
					t.Fatalf("%s: restored model differs: %v", p.name, err)
				}
				for _, in := range p.inputs {
					matrixIR(t, &restored, in, lines[n])
					matrixIR(t, roots[i], in, lines[n])
					n++
				}
				roots[i] = &restored
			}
			t.Logf("%d functions, %d native observations, 121 conversion pairs", len(roots), n)
			t.Run("Lean", func(t *testing.T) { matrixLean(t, roots, probes, lines) })
			t.Run("Compatibility", func(t *testing.T) {
				if _, err := exec.LookPath("lean"); err != nil {
					t.Skip("Lean unavailable")
				}
				matrixCompatibility(t, roots)
			})
		})
	}
}

// Share only the renderer's fixed runtime, keeping each model in its own
// namespace. Check both implementations against the Go observations.
func matrixLean(t *testing.T, roots []*Program, probes []matrixProbe, lines []string) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean unavailable")
	}
	var batch strings.Builder
	var claims, proofs []string
	batch.WriteString(interpreter + "\n" + integerSupport + "\n" + panicSupport + "\n")
	for i, p := range probes {
		model, abi, err := RenderWithInterface(roots[i], "auto")
		if err != nil {
			t.Fatalf("%s: %v", p.name, err)
		}
		body := strings.TrimPrefix(model, interpreter+"\n")
		body = strings.TrimPrefix(body, integerSupport+"\n")
		body = strings.TrimPrefix(body, panicSupport+"\n")
		fmt.Fprintf(&batch, "namespace %s\n%s\n", p.name, body)
		for _, in := range p.inputs {
			line := lines[0]
			lines = lines[1:]
			want := "(" + strings.Join(strings.Fields(line), ", ") + ")"
			switch abi.Adapter {
			case "panic-outcome":
				if line == "panic" {
					want = ".panic"
				} else {
					want = ".done " + want
				}
			case "checked-option":
				if line == "panic" {
					want = "none"
				} else {
					want = "some " + want
				}
			case "direct":
			default:
				t.Fatalf("%s: unsupported adapter %q", p.name, abi.Adapter)
			}
			for _, impl := range []string{"implementation", "interpreted"} {
				fmt.Fprintf(&batch, "#guard %s (%s) (%s) == %s\n", impl, matrixLiteral(in.x, p.x), matrixLiteral(in.y, p.y), want)
			}
		}
		fmt.Fprintf(&batch, "end %s\n", p.name)
		claims = append(claims, p.name+".Agreement")
		proofs = append(proofs, p.name+".validated")
	}
	fmt.Fprintf(&batch, "theorem checked : %s := ⟨%s⟩\n#print axioms checked\n", strings.Join(claims, " ∧ "), strings.Join(proofs, ", "))
	start := time.Now()
	defer func() { t.Logf("batch bytes=%d check duration=%v", batch.Len(), time.Since(start)) }()
	if _, out, err := check.Run(batch.String()); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
}
