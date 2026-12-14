package core_test

import (
	"fmt"
	"math/bits"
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

func TestBitsLenTargets(t *testing.T) {
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOOS", "linux")
			t.Setenv("GOARCH", arch)
			p := evalLoad(t, ".", "math/bits", "Len")
			var replay strings.Builder
			for _, x := range []uint64{0, 1, 7, 8, 15, 16, 255, 256, 65535, 65536, 1 << 31, 1 << 32, 1 << 63, ^uint64(0)} {
				if arch == "386" {
					x = uint64(uint32(x))
				}
				got, err := core.Eval(p, []core.Value{{Word: x}})
				if err != nil || len(got) != 1 || got[0].Word != uint64(bits.Len64(x)) {
					t.Fatalf("Len(%d) = %v, %v", x, got, err)
				}
				fmt.Fprintf(&replay, "example : implementation %d = %d := by decide\n", x, bits.Len64(x))
			}
			model, err := core.Render(p, "auto")
			if err != nil {
				t.Fatal(err)
			}
			if _, err := exec.LookPath("lean"); err != nil {
				t.Skip("Lean required for replay")
			}
			const audit = "\ntheorem checked : Agreement := validated\n#print axioms checked\n"
			if _, out, err := check.Run(model + "\n" + replay.String() + audit); err != nil {
				t.Fatalf("Len replay: %v\n%.2000s", err, out)
			}
		})
	}
}

func TestBreakPatternsRejectsEscapingReceiver(t *testing.T) {
	dir := t.TempDir()
	t.Setenv("GOWORK", "off")
	const body = `package borrow

type state uint64
var escaped *state
func advance(p *state) uint64 { return p.Next() }
func (r *state) Next() uint64 { %s; *r ^= *r << 13; return uint64(*r) }
func Scatter(xs []uint64, lo, hi int) {
 r := state(hi-lo)
 %s
 for i := lo; i < hi; i++ { %s }
}
`
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte(testutil.GoMod("example.org/borrow")), 0600); err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct{ method, caller, loop, diagnostic string }{
		{"escaped = r", "", "xs[i] = r.Next()", "receiver escapes or aliases"},
		{"", "escaped = &r", "xs[i] = r.Next()", "unsupported scalar local"},
		{"", "s := state(lo); p := &r; if lo != 0 { p = &s }; lo += int(p.Next() & 1)", "xs[i] = r.Next()", "unsupported scalar local"},
		{"", "lo += int(advance(&r) & 1)", "xs[i] = r.Next()", "unsupported scalar local"},
		{"", "", "s := state(i); xs[i] = r.Next() ^ s.Next()", "unsupported scalar local"},
	} {
		if err := os.WriteFile(filepath.Join(dir, "borrow.go"), []byte(fmt.Sprintf(body, tc.method, tc.caller, tc.loop)), 0600); err != nil {
			t.Fatal(err)
		}
		if _, err := core.Load(dir, ".", "Scatter"); err == nil || !strings.Contains(err.Error(), tc.diagnostic) {
			t.Fatalf("expected rejection of pointer escape or loop allocation in %q %q %q, got %v", tc.method, tc.caller, tc.loop, err)
		}
	}
}

func TestBreakPatternsNativeReplay(t *testing.T) {
	type window struct {
		Xs   []uint64
		A, B int
	}
	var cases []window
	for _, length := range []int{0, 1, 7, 8, 9, 15, 16, 17, 32, 50} {
		for _, offset := range []int{0, 3} {
			data := make([]uint64, length+offset)
			if offset > 0 {
				data = append(data, 11, 12)
			}
			for i := range data {
				data[i] = uint64(i)
			}
			if length > 1 {
				data[offset], data[offset+1] = ^uint64(0), 1<<63
			}
			cases = append(cases, window{data, offset, offset + length})
		}
	}
	const bridge = `package slices
func VergoBreakPatterns(xs []uint64, a, b int) { breakPatternsOrdered(xs, a, b) }
`
	const runner = `package main
import ("encoding/json"; "os"; "slices")
func main() {
 var cases []struct { Xs []uint64; A, B int }
 if err := json.NewDecoder(os.Stdin).Decode(&cases); err != nil { panic(err) }
 out := make([][]uint64, len(cases))
 for i, tc := range cases {
  slices.VergoBreakPatterns(tc.Xs, tc.A, tc.B)
  out[i] = tc.Xs
 }
 if err := json.NewEncoder(os.Stdout).Encode(out); err != nil { panic(err) }
}
`
	const helper = "breakPatternsOrdered"
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			native := replayNativeSliceHelperOn[[]uint64](t, "linux", arch, helper, bridge, runner, cases)
			var replay strings.Builder
			for i, tc := range cases {
				if tc.B-tc.A < 8 && !slices.Equal(tc.Xs, native[i]) {
					t.Fatalf("short window changed: %+v", tc)
				}
				fmt.Fprintf(&replay, "example : implementation %s %d %d = some %s := by decide\n", insertionList(tc.Xs), tc.A, tc.B, insertionList(native[i]))
			}
			p := evalLoad(t, ".", "slices", helper)
			for i, tc := range cases {
				old := slices.Clone(tc.Xs)
				got, err := core.Eval(p, []core.Value{{Slice: tc.Xs}, {Word: uint64(tc.A)}, {Word: uint64(tc.B)}})
				if err != nil || len(got) != 1 || !slices.Equal(got[0].Slice, native[i]) || !slices.Equal(tc.Xs, old) {
					t.Fatalf("window [%d,%d): IR = %v, %v, native = %v", tc.A, tc.B, got, err, native[i])
				}
			}
			t.Run("Lean", func(t *testing.T) {
				if _, err := exec.LookPath("lean"); err != nil {
					t.Skip("Lean required")
				}
				model, err := core.Render(p, "break-patterns")
				if err != nil {
					t.Fatal(err)
				}
				const audit = "\ntheorem checked : Agreement := validated\n#print axioms checked\n"
				if _, out, err := check.Run(model + "\n" + replay.String() + audit); err != nil {
					t.Fatalf("Lean replay: %v\n%.3500s", err, out)
				}
				checkBreakPatternsRendererMutation(t, model, audit)
			})
		})
	}
}

func checkBreakPatternsRendererMutation(t *testing.T, model, audit string) {
	t.Helper()
	cut := strings.LastIndex(model, "\n-- Agreement certificate")
	if cut < 0 {
		t.Fatal("missing outer Agreement")
	}
	const before = "(.done mem)"
	if strings.Count(model[:cut], before) != 1 {
		t.Fatal("missing executable loop exit")
	}
	mutation := strings.Replace(model[:cut], before, "(.done [])", 1)
	const probe = `
example : implementation [9,8,7,6,5,4,3,2] 0 8 = some [] := by decide
theorem checked : True := trivial
#print axioms checked
`
	if _, out, err := check.Run(mutation + probe); err != nil {
		t.Fatalf("mutant not executable: %v\n%.2000s", err, out)
	}
	if _, out, err := check.Run(mutation + model[cut:] + audit); err == nil || !strings.Contains(out, "error:") ||
		(!strings.Contains(out, "Model.lean:") && !strings.Contains(out, "Audit.lean:")) {
		t.Fatalf("changed loop exit not rejected by Agreement: %v\n%.2000s", err, out)
	}
}
