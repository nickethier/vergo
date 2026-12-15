package core_test

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/testutil"
)

type pivotCase struct {
	Name   string
	Xs     []uint64
	Lo, Hi int
	Hint   int
}

type pivotResult struct {
	Pivot, Hint int
	Xs          []uint64
}

func TestChoosePivotNativeReplay(t *testing.T) {
	var cases []pivotCase
	for _, length := range []int{1, 2, 7, 8, 13, 49, 50, 51, 100} {
		for _, pattern := range []string{"increasing", "decreasing", "mixed", "duplicate"} {
			// Offset the window and protect both sides with distinct sentinels.
			xs := make([]uint64, length+4)
			xs[0], xs[1], xs[length+2], xs[length+3] = 99, 100, 101, 102
			for i := range length {
				switch pattern {
				case "increasing":
					xs[i+2] = 1<<63 + uint64(i)
				case "decreasing":
					xs[i+2] = uint64(length - i)
				case "mixed":
					xs[i+2] = uint64(i % 5)
				case "duplicate":
					xs[i+2] = 7
				}
			}
			hint := 1
			if pattern == "decreasing" && length >= 8 {
				hint = 0
				if length >= 50 {
					hint = 2
				}
			}
			if pattern == "mixed" && length >= 8 {
				hint = -1
			}
			cases = append(cases, pivotCase{fmt.Sprintf("%s/%d", pattern, length), xs, 2, length + 2, hint})
		}
	}
	// The short-window path performs no reads. Exercise the 386 arithmetic
	// boundary without allocating a slice with nearly two billion elements.
	cases = append(cases, pivotCase{"near-max-int32/no-reads", nil, 1<<31 - 8, 1<<31 - 1, 1})
	const bridge = `package slices
func VergoChoosePivot(xs []uint64, lo, hi int) (int, int) {
	p, h := choosePivotOrdered(xs, lo, hi)
	return p, int(h)
}
`
	const runner = `package main
import ("encoding/json"; "os"; "slices")
func main() {
	var cases []struct { Xs []uint64; Lo, Hi int }
	if err := json.NewDecoder(os.Stdin).Decode(&cases); err != nil { panic(err) }
	type result struct { Pivot, Hint int; Xs []uint64 }
	results := make([]result, len(cases))
	for i, tc := range cases {
		p, h := slices.VergoChoosePivot(tc.Xs, tc.Lo, tc.Hi)
		results[i] = result{p, h, tc.Xs}
	}
	if err := json.NewEncoder(os.Stdout).Encode(results); err != nil { panic(err) }
}
`
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			native := replayNativeSliceHelperOn[pivotResult](t, "linux", arch, "choosePivotOrdered", bridge, runner, cases)
			var replay strings.Builder
			var mixed bool
			for i, tc := range cases {
				want := native[i]
				if want.Pivot < tc.Lo || want.Pivot >= tc.Hi || want.Hint < 0 || want.Hint > 2 ||
					tc.Hint >= 0 && want.Hint != tc.Hint || !slices.Equal(tc.Xs, want.Xs) {
					t.Fatalf("%s: unexpected Go result: %+v", tc.Name, want)
				}
				mixed = mixed || strings.HasPrefix(tc.Name, "mixed/") && want.Hint == 0
				fmt.Fprintf(&replay, "example : implementation %s %d %d = some (%d, %d) := by decide\n",
					insertionList(tc.Xs), tc.Lo, tc.Hi, want.Pivot, want.Hint)
			}
			if !mixed {
				t.Fatal("mixed corpus did not produce an unknown hint")
			}
			p := evalLoad(t, ".", "slices", "choosePivotOrdered")
			if p.Writable || !slices.Equal(p.Inputs, []string{"[]uint64", "int", "int"}) || !slices.Equal(p.Results, []string{"int", "int"}) {
				t.Fatalf("incorrect pivot ABI: %v → %v", p.Inputs, p.Results)
			}
			for i, tc := range cases {
				xs := slices.Clone(tc.Xs)
				got, err := core.Eval(p, []core.Value{{Slice: xs}, {Word: uint64(tc.Lo)}, {Word: uint64(tc.Hi)}})
				want := native[i]
				if err != nil || len(got) != 2 || got[0].Word != uint64(want.Pivot) || got[1].Word != uint64(want.Hint) || !slices.Equal(xs, tc.Xs) {
					t.Fatalf("%s: IR returned %v, %v; native returned (%d, %d)", tc.Name, got, err, want.Pivot, want.Hint)
				}
			}
			t.Run("Lean", func(t *testing.T) {
				if _, err := exec.LookPath("lean"); err != nil {
					t.Skip("Lean required")
				}
				model, err := core.Render(p, "choose-pivot")
				if err != nil {
					t.Fatal(err)
				}
				const audit = "\ntheorem checked : Agreement := validated\n#print axioms checked\n"
				if _, out, err := check.Run(model + "\n" + replay.String() + audit); err != nil {
					t.Fatalf("agreement or replay failed: %v\n%.2000s", err, out)
				}
				checkChoosePivotMutation(t, model, audit)
			})
		})
	}
}

func TestChoosePivotRejectsAmbiguousBorrow(t *testing.T) {
	pivotFixture(t, `package pivot
func nest(p *int) int { *p += 5; return *p }
func ambiguous(a int) (int, int) { s := a; return s, nest(&s) }
func reversed(a int) (int, int) { s := a; return nest(&s), s }
func acrossBlocks(a int, flag bool) (int, bool) { s := a; return s, flag && nest(&s) != 0 }
func viaAlias(a int) (int, int) { s := a; p := &s; return *p, nest(&s) }
func forward(p *int) (int, int) { q := &*p; return *q, nest(p) }
func indirect(a int) (int, int) { s := a; return forward(&s) }
func serialized(a int) (int, int) { s := a; before := s; after := nest(&s); return before, after }
`)
	for _, name := range []string{"ambiguous", "reversed", "acrossBlocks", "viaAlias", "indirect"} {
		if _, err := core.Load(".", ".", name); err == nil || !strings.Contains(err.Error(), "ambiguous scalar read and borrow") {
			t.Fatalf("%s: expected ambiguous scalar read and borrow rejection, got %v", name, err)
		}
	}
	p := evalLoad(t, ".", ".", "serialized")
	got, err := core.Eval(p, []core.Value{{Word: 1}})
	if err != nil || len(got) != 2 || got[0].Word != 1 || got[1].Word != 6 {
		t.Fatalf("serialized borrow: got %v, %v; want [1 6]", got, err)
	}
}

func TestChoosePivotSignedOverflow386(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "386")
	pivotFixture(t, `package pivot
func sub(xs []uint64, a, b int) (int, int) { return a - b, 1 }
func div(xs []uint64, a, b int) (int, int) { return a / b, 1 }
`)
	for _, tc := range []struct {
		fn   string
		a, b int64
		want int64
	}{
		{"sub", 1<<31 - 1, -1, -1 << 31},
		{"sub", -1 << 31, 1, 1<<31 - 1},
		{"sub", 1<<31 - 1, 0, 1<<31 - 1},
		{"div", -1 << 31, -1, -1 << 31},
		{"div", -1 << 31, -3, 715827882},
	} {
		p := evalLoad(t, ".", ".", tc.fn)
		got, err := core.Eval(p, []core.Value{{}, {Word: uint64(tc.a)}, {Word: uint64(tc.b)}})
		if err != nil || len(got) != 2 || got[0].Word != uint64(tc.want) || got[1].Word != 1 {
			t.Fatalf("%+v: got %v, %v", tc, got, err)
		}
		want := fmt.Sprintf("some (%d, 1)", tc.want)
		if _, err := exec.LookPath("lean"); err == nil {
			model, err := core.Render(p, "auto")
			if err != nil {
				t.Fatal(err)
			}
			audit := fmt.Sprintf("\ntheorem checked : implementation [] (%d) (%d) = %s := by decide\n#print axioms checked\n", tc.a, tc.b, want)
			if _, out, err := check.Run(model + audit); err != nil {
				t.Fatalf("%+v: Lean replay failed: %v\n%.1500s", tc, err, out)
			}
		}
	}
}

func pivotFixture(t *testing.T, source string) {
	t.Helper()
	t.Setenv("GOWORK", "off")
	dir := t.TempDir()
	for name, body := range map[string]string{"go.mod": testutil.GoMod("example.org/pivot"), "pivot.go": source} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	t.Chdir(dir)
}

func checkChoosePivotMutation(t *testing.T, model, audit string) {
	t.Helper()
	before, after := "(some (bound3.1, 1))", "(some ((bound3.1 + 1), 1))"
	cut := strings.LastIndex(model, "\n-- Agreement certificate")
	if cut < 0 || strings.Count(model[:cut], before) != 1 {
		t.Fatal("missing executable ninther result")
	}
	mutant := strings.Replace(model[:cut], before, after, 1)
	example := "\nexample : implementation (List.range 50) 0 50 = some (25, 1) := by decide\n"
	if _, out, err := check.Run(mutant + example + "\ntheorem checked : True := trivial\n#print axioms checked\n"); err != nil {
		t.Fatalf("mutant did not elaborate or change output: %v\n%.1500s", err, out)
	}
	if _, out, err := check.Run(mutant + model[cut:] + audit); err == nil || !strings.Contains(out, "unsolved goals") {
		t.Fatalf("fixed quotation accepted changed result: %v\n%.1500s", err, out)
	}
}

// The same Go addition must survive changes to unused parameters, helper
// boundaries and the presence of a string operation in the function body.
func TestIntArithmeticInvariant(t *testing.T) {
	pivotFixture(t, `package main
func Plain(a,b int) int {return a+b}
func Unused(xs []uint64,a,b int) int {return a+b}
func Helper(xs []uint64,a,b int) int {return Plain(a,b)}
func Mixed(xs []uint64,a,b int) int {if "abc"[b]=='x' {return 0};return a+b}
func main() {
 a:=int(^uint(0)>>1)
 println(Plain(a,1),Unused(nil,a,1),Helper(nil,a,1),Mixed(nil,a,1))
}`)
	t.Setenv("GOOS", "linux")
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			raw, err := exec.Command("go", "run", ".").CombinedOutput()
			if err != nil {
				t.Fatalf("%v: %s", err, raw)
			}
			var native [4]int64
			if _, err := fmt.Sscan(string(raw), &native[0], &native[1], &native[2], &native[3]); err != nil {
				t.Fatal(err)
			}
			maxInt := int64(1)<<(bits-1) - 1
			for i, name := range []string{"Plain", "Unused", "Helper", "Mixed"} {
				p := evalLoad(t, ".", ".", name)
				args := []core.Value{{Word: uint64(maxInt)}, {Word: 1}}
				input := fmt.Sprintf("%d 1", maxInt)
				want := fmt.Sprintf("(%d)", native[i])
				if name != "Plain" {
					args = append([]core.Value{{}}, args...)
					input = "[] " + input
					if name == "Mixed" {
						want = ".done " + want
					} else {
						want = "some " + want
					}
				}
				got, err := core.Eval(p, args)
				if p.Bits != bits || native[i] != -maxInt-1 || err != nil || len(got) != 1 || int64(got[0].Word) != native[i] {
					t.Fatalf("%s: got %v, %v; native %v", name, got, err, native[i])
				}
				model, err := core.Render(p, "auto")
				if err != nil {
					t.Fatal(err)
				}
				if _, err := exec.LookPath("lean"); err == nil {
					probe := fmt.Sprintf("\ntheorem checked : implementation %s = %s := by decide\nexample : interpreted %s = %s := by decide\n#print axioms checked\n", input, want, input, want)
					if _, out, err := check.Run(model + probe); err != nil {
						t.Fatalf("%s: %v\n%.1500s", name, err, out)
					}
				}
			}
		})
	}
}
