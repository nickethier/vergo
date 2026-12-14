//go:build stdlib

package main

import (
	"errors"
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

const breakPatternsProof = "../../examples/slices/BreakPatterns.proof"

func breakPatternsArgs(pkg string) []string {
	return []string{"-profile", "mutable", "-spec", "break-patterns", "-pkg", pkg, "-func", "breakPatternsOrdered"}
}

func TestBreakPatternsCLI(t *testing.T) {
	t.Setenv("GOOS", "linux")
	args := breakPatternsArgs("slices")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			var packet struct {
				Status  string
				Modules map[string]string
				Hashes  map[string]string `json:"module_sha256"`
				Sites   []core.Obligation `json:"obligations"`
			}
			mutableJSON(t, "obligations", args, &packet)
			if packet.Status != "obligations_generated" {
				t.Fatalf("unexpected status %q", packet.Status)
			}
			for _, name := range []string{"Model", "Target", "BitsLen", "Partition", "Contract", "Audit"} {
				if src := packet.Modules[name]; src == "" || packet.Hashes[name] != digest([]byte(src)) {
					t.Fatalf("missing or unhashed module %s", name)
				}
			}
			// Agreement includes the extracted callee chain, not just the outer loop.
			for _, fn := range []string{"breakPatternsOrdered", "Next", "nextPowerOfTwo", "Len", "Len32", "Len64"} {
				if !slices.ContainsFunc(packet.Sites, func(site core.Obligation) bool { return site.Function == fn && site.Location.Line > 0 }) {
					t.Fatalf("no source-linked obligations for %s", fn)
				}
			}
			if _, err := exec.LookPath("lean"); err != nil {
				t.Skip("Lean required")
			}
			var validated report
			mutableJSON(t, "validate", args, &validated)
			if validated.Status != "translation_validated" || len(validated.Certificate) != 64 {
				t.Fatalf("missing Agreement: %+v", validated)
			}
			checked := replayCheck(t, "model_proved", append(slices.Clone(args), "-proof", breakPatternsProof)...)
			if checked.IR != validated.IR || checked.Certificate != validated.Certificate || checked.Translation != "mutable_ir_model_agreement" ||
				!strings.Contains(checked.Diagnostics, "[propext, Classical.choice, Quot.sound]") {
				t.Fatalf("unexpected proof evidence: %+v", checked)
			}
		})
	}
}

func TestBreakPatternsSourceMutation(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	dir, err := exec.Command("go", "list", "-f", "{{.Dir}}", "slices").Output()
	if err != nil {
		t.Fatal(err)
	}
	stdlib := strings.TrimSpace(string(dir))
	readDecl := func(file, decl string) string {
		t.Helper()
		src, err := os.ReadFile(filepath.Join(stdlib, file))
		if err != nil {
			t.Fatal(err)
		}
		_, rest, found := strings.Cut(string(src), "\n"+decl)
		body, _, ended := strings.Cut(rest, "\n}\n")
		if !found || !ended {
			t.Fatalf("missing %s in %s", decl, file)
		}
		return decl + body + "\n}\n"
	}
	body := readDecl("zsortordered.go", "func breakPatternsOrdered[")
	const from = "idx := a + (length/4)*2 - 1"
	if strings.Count(body, from) != 1 {
		t.Fatal("expected a unique first swap cursor")
	}
	source := "package mutant\nimport (\"cmp\"; \"math/bits\")\ntype xorshift uint64\n" +
		readDecl("sort.go", "func (r *xorshift) Next(") + readDecl("sort.go", "func nextPowerOfTwo(") +
		strings.Replace(body, from, "idx := a - 1", 1)
	proof, err := filepath.Abs(breakPatternsProof)
	if err != nil {
		t.Fatal(err)
	}
	t.Chdir(t.TempDir())
	t.Setenv("GOWORK", "off")
	for name, text := range map[string]string{"go.mod": testutil.GoMod("example.org/mutant"), "mutant.go": source} {
		if err := os.WriteFile(name, []byte(text), 0600); err != nil {
			t.Fatal(err)
		}
	}
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			checkBreakPatternsSourceMutation(t, proof)
		})
	}
}

func checkBreakPatternsSourceMutation(t *testing.T, proof string) {
	t.Helper()
	args := breakPatternsArgs(".")
	var validated report
	mutableJSON(t, "validate", args, &validated)
	if validated.Status != "translation_validated" {
		t.Fatalf("could not validate source mutant: %+v", validated)
	}
	p, err := core.Load("", ".", "breakPatternsOrdered")
	if err != nil {
		t.Fatal(err)
	}
	if _, err := core.Eval(p, []core.Value{{Slice: []uint64{0, 1, 2, 3, 4, 5, 6, 7}}, {Word: 0}, {Word: 8}}); !errors.Is(err, core.ErrInvalid) {
		t.Fatalf("expected mutant to read before start of slice, got %v", err)
	}
	// At lo = 0 there is no result; this refutes totality independently of the proof script.
	var packet struct{ Modules map[string]string }
	mutableJSON(t, "obligations", args, &packet)
	var modules []check.Module
	for _, name := range []string{"Model", "Target", "Partition", "BitsLen", "Contract"} {
		modules = append(modules, check.Module{Name: name, Source: packet.Modules[name]})
	}
	const refutation = `import Contract

theorem checked : ¬ Contract.Contract := by
  intro contract
  obtain ⟨result, returned, _⟩ := contract [0,1,2,3,4,5,6,7] 0 8 (by decide) (by decide) (by decide)
  have invalid : implementation [0,1,2,3,4,5,6,7] 0 8 = none := by decide
  change implementation [0,1,2,3,4,5,6,7] 0 8 = some result at returned
  rw [invalid] at returned
  contradiction

#print axioms checked
`
	modules = append(modules, check.Module{Name: "Audit", Source: refutation})
	if _, out, err := check.RunModules(modules); err != nil {
		t.Fatalf("negative-index case did not refute totality: %v\n%.2000s", err, out)
	}
	// With an offset, the read is legal for the slice but corrupts the window's prefix.
	in := []uint64{0, 1, 2, 3, 4, 5, 6, 7, 8}
	got, err := core.Eval(p, []core.Value{{Slice: in}, {Word: 1}, {Word: 9}})
	if err != nil || len(got) != 1 || got[0].Slice[0] == in[0] {
		t.Fatalf("expected exterior corruption, got %v, %v", got, err)
	}
	failed := replayCheck(t, "unknown", append(args, "-proof", proof)...)
	if failed.IR != validated.IR || !strings.Contains(failed.Diagnostics, "Proof.lean:") || !strings.Contains(failed.Diagnostics, "error:") {
		t.Fatalf("expected the same mutant projection to fail at the contract proof: %+v", failed)
	}
}
